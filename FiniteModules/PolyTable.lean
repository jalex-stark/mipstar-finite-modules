import FiniteModules.PolySpell
import FiniteModules.Game

/-! The list of tests and the list of forbidden plays are printed in polynomial
time, and every question number in that list is polynomially bounded. -/
noncomputable section
namespace FiniteModules.Poly
open MIPStar.Machine hiding step
open Gadget Wire Packet

variable {α β : Type} [DEnc α] [DEnc β]

section Small
/-- A number computed in polynomial time whose value is also polynomial. -/
def Small (f : α → ℕ) : Prop := PolyTime f ∧ PolyBound f

lemma Small.const (k : ℕ) : Small fun _ : α => k := ⟨PolyTime.const k,PolyBound.const k⟩
lemma Small.add {f g : α → ℕ} (hf : Small f) (hg : Small g) : Small fun t => f t + g t :=
  ⟨hf.1.natAdd hg.1,hf.2.add hg.2⟩
lemma Small.mul {f g : α → ℕ} (hf : Small f) (hg : Small g) : Small fun t => f t * g t :=
  ⟨hf.1.natMul hg.1,hf.2.mul hg.2⟩
lemma Small.ite {p : α → Prop} [DecidablePred p] {f g : α → ℕ}
    (hp : PolyTime fun t => decide (p t)) (hf : Small f) (hg : Small g) :
    Small fun t => if p t then f t else g t :=
  ⟨PolyTime.ite hp hf.1 hg.1,(hf.2.add hg.2).mono fun t => by split <;> omega⟩
lemma Small.length {l : α → List β} (h : PolyTime l) : Small fun t => (l t).length :=
  ⟨h.natOfLength,h.sizeBound.mono fun _ => (length_lt_dsize _).le⟩
lemma Small.pair {f g : α → ℕ} (hf : Small f) (hg : Small g) :
    Small fun t => Encodable.encode (f t,g t) := by
  simp only [Encodable.encode_prod_val,Encodable.encode_nat,Nat.pair]
  exact Small.ite (hf.1.natLt hg.1) ((hg.mul hg).add hf) (((hf.mul hf).add hf).add hg)
lemma Small.eq {f g : α → ℕ} (hf : Small f) (h : ∀ t, f t = g t) : Small g :=
  (funext h : f = g) ▸ hf

lemma bound_sum {X : Type} (s : Finset X) (f : X → α → ℕ) (h : ∀ x, PolyBound (f x)) :
    PolyBound fun t => ∑ x ∈ s, f x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyBound.const 0
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih
end Small

section Codes
open Addresses
local instance : Primcodable Site := Primcodable.ofEquiv _ (Fintype.equivFin Site)
variable {e x y z : α → ℕ}

theorem code_small (he : Small e) (hx : Small x) (hy : Small y) (hz : Small z)
    (s : Shape) (p : (test s).Loc) : Small fun t => code s (e t,x t,y t,z t) p := by
  have dbl {f : α → ℕ} (hf : Small f) : Small fun t => 2 * f t := (Small.const 2).mul hf
  have odd {f : α → ℕ} (hf : Small f) : Small fun t => 2 * f t + 1 := (dbl hf).add (Small.const 1)
  rcases p with (p|h)
  · rcases p with (p|p|⟨i,p⟩)
    · exact Small.const (Encodable.encode ((.inl (.inl p)) : Key))
    · exact Small.const (Encodable.encode ((.inl (.inr (.inl p))) : Key))
    · have hi : Small fun t => select (e t,x t,y t,z t) i := by
        fin_cases i
        · exact hx
        · exact hy
        · exact hz
      exact (dbl (odd (odd (hi.pair (Small.const (Encodable.encode p)))))).eq fun t => rfl
  · exact (odd (he.pair (Small.const (Fintype.equivFin (test s).H h).val))).eq fun t => rfl

/-- Dominates every address used in a template. -/
def total (u : Args) : ℕ := ∑ s : Shape, ∑ p : (test s).Loc, code s u p

lemma code_total (s : Shape) (u : Args) (p : (test s).Loc) : code s u p ≤ total u :=
  (Finset.single_le_sum (f := fun p => code s u p) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ p)).trans (Finset.single_le_sum
      (f := fun s => ∑ p : (test s).Loc, code s u p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s))

lemma total_bound (he : Small e) (hx : Small x) (hy : Small y) (hz : Small z) :
    PolyBound fun t => total (e t,x t,y t,z t) :=
  bound_sum _ _ fun s => bound_sum _ _ fun p => (code_small he hx hy hz s p).2

lemma table_total (s : Shape) (u : Args) (p : Play) (hp : p ∈ Template.table s u) :
    p.1 ≤ total u ∧ p.2.1 ≤ total u := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨code_total _ _ _,code_total _ _ _⟩

instance : DEnc Wire.Kind := finEnc _

theorem table_poly {s : α → Shape} (hs : PolyTime s)
    (he : Small e) (hx : Small x) (hy : Small y) (hz : Small z) :
    PolyTime fun t => Template.table (s t) (e t,x t,y t,z t) := by
  have key (r : Shape) (l : List (Template.Record r)) :
      PolyTime fun t => l.map (Template.print r (e t,x t,y t,z t)) := by
    induction l with
    | nil => exact PolyTime.const ([] : List Play)
    | cons p l ih =>
      have h : PolyTime fun t => Template.print r (e t,x t,y t,z t) p :=
        (code_small he hx hy hz r p.1).1.pair
          ((code_small he hx hy hz r p.2.1).1.pair (PolyTime.const _))
      exact h.listCons ih
  exact choose hs (f := fun r t => Template.table r (e t,x t,y t,z t)) fun r => key r _
end Codes

variable {L : Type} [Fintype L]
instance termEnc : DEnc (Term L) := finEnc _
instance eqnEnc : DEnc (Word.Equality L) := viaEnc (eqEquiv L) (eqEquiv L).injective

section Equations
lemma eqn_poly {n : α → Bool} {x y : α → List (Term L)} (hn : PolyTime n)
    (hx : PolyTime x) (hy : PolyTime y) : PolyTime fun t => (⟨n t,x t,y t⟩ : Eqn L) :=
  (hn.pair (hx.pair hy)).congr fun _ => rfl
lemma fields_poly : PolyTime (eqEquiv L) := PolyTime.id.congr fun _ => rfl
lemma neg_poly : PolyTime (@Word.Equality.neg L) := PolyTime.fst.comp fields_poly
lemma letters_poly : PolyTime (@letters L) := by
  have h₁ : PolyTime (@Word.Equality.lhs L) := (PolyTime.fst.comp PolyTime.snd).comp fields_poly
  have h₂ : PolyTime (@Word.Equality.rhs L) := (PolyTime.snd.comp PolyTime.snd).comp fields_poly
  exact h₁.listAppend (PolyTime.listMap h₂.listReverse ((fixed Word.invert).comp PolyTime.snd))
lemma full_poly : PolyTime (@full L) := PolyTime.listCons (PolyTime.const _) PolyTime.id
end Equations

section Rows
variable {q : α → Eqn L} {e i : α → ℕ}

abbrev len (x : Eqn L) := (letters x).length

lemma len_small (hq : PolyTime q) : Small fun t => len (q t) := Small.length (letters_poly.comp hq)

lemma next_small (he : Small e) (hi : Small i) (hq : PolyTime q) :
    Small fun t => nextArg (e t) (i t) (len (q t)) := by
  have h := (((Small.const 2).mul (he.pair hi)).add (Small.const 1)).add (Small.const 1)
  exact Small.ite (hi.1.natLt (len_small hq).1) (h.eq fun t => rfl) (Small.const 0)

lemma kind_poly (hi : Small i) (hq : PolyTime q) :
    PolyTime fun t => nextKind (i t) (len (q t)) :=
  PolyTime.ite (hi.1.natLt (len_small hq).1) (PolyTime.const _) (PolyTime.const _)

/-- Arguments of the last row and of the multiplication rows. -/
def lastArgs (e : ℕ) (x : Eqn L) : Addresses.Args := (stepId e 0,0,0,nextArg e 0 (len x))
def mulArgs (e : ℕ) (x : Eqn L) (i : ℕ) : Addresses.Args :=
  (stepId e (i+1),oldArg ((letters x).getD i Term.id),nextArg e (i+1) (len x),nextArg e i (len x))

lemma old_small (hi : Small i) (hq : PolyTime q) :
    Small fun t => oldArg ((letters (q t)).getD (i t) Term.id) := by
  refine ⟨(fixed oldArg).comp ((letters_poly.comp hq).listGetDNat hi.1 (PolyTime.const _)),?_⟩
  letI := Fintype.ofFinite (Term L)
  refine (PolyBound.const (Finset.univ.sup (oldArg (L := L)))).mono fun t => ?_
  exact Finset.le_sup (f := oldArg) (Finset.mem_univ _)

lemma last_poly (he : Small e) (hq : PolyTime q) : PolyTime fun t => last (e t) (q t) :=
  table_poly ((neg_poly.comp hq).pair ((PolyTime.const _).pair ((PolyTime.const _).pair
    (kind_poly (Small.const 0) hq)))) (he.pair (Small.const 0)) (Small.const 0) (Small.const 0)
    (next_small he (Small.const 0) hq)

lemma last_bound (he : Small e) (hq : PolyTime q) :
    PolyBound fun t => total (lastArgs (e t) (q t)) :=
  total_bound (he.pair (Small.const 0)) (Small.const 0) (Small.const 0)
    (next_small he (Small.const 0) hq)

lemma mul_poly (he : Small e) (hq : PolyTime q) (hi : Small i) :
    PolyTime fun t => mul (e t) (q t) (i t) := by
  have hj := hi.add (Small.const 1)
  exact table_poly ((PolyTime.const false).pair (((fixed kind).comp
    ((letters_poly.comp hq).listGetDNat hi.1 (PolyTime.const _))).pair
      ((kind_poly hj hq).pair (kind_poly hi hq))))
    (he.pair hj) (old_small hi hq) (next_small he hj hq) (next_small he hi hq)

lemma mul_bound (he : Small e) (hq : PolyTime q) (hi : Small i) :
    PolyBound fun t => total (mulArgs (e t) (q t) (i t)) := by
  have hj := hi.add (Small.const 1)
  exact total_bound (he.pair hj) (old_small hi hq) (next_small he hj hq) (next_small he hi hq)
end Rows

section Unary
/-- The first `n` numbers in unary. -/
def tally (n : ℕ) : List (List Unit) := (List.range n).map fun i => List.replicate i ()

lemma tally_poly {l : α → List β} (h : PolyTime l) : PolyTime fun t => tally (l t).length := by
  have hr : PolyTime fun t => List.replicate (l t).length () := h.listLength
  refine (PolyTime.listMap (l := fun t => List.range (l t).length)
    (f := fun p : α × ℕ => List.replicate (min p.2 (List.replicate (l p.1).length ()).length) ())
    h.listRange (PolyTime.natToUnaryCapped PolyTime.snd (hr.comp PolyTime.fst))).congr fun t => ?_
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.length_replicate,min_eq_left (List.mem_range.mp hi).le]

omit [DEnc α] in
lemma tally_flat (n : ℕ) (f : ℕ → List α) :
    (List.range n).flatMap f = (tally n).flatMap fun i => f i.length := by
  rw [tally,List.flatMap_map]
  simp
end Unary

section Bans
abbrev At (L : Type) := File L × List Unit
abbrev At' (L : Type) := At L × List Unit

def row (t : At L) : Eqn L := (full t.1).getD t.2.length blank

lemma row_poly : PolyTime (row (L := L)) :=
  (full_poly.comp PolyTime.fst).listGetD PolyTime.snd (PolyTime.const _)
lemma snd_small {γ : Type} [DEnc γ] : Small fun t : γ × List Unit => t.2.length :=
  Small.length PolyTime.snd

theorem emit_poly : PolyTime fun t : At L => emit t.2.length (row t) := by
  have h₂ : PolyTime fun t : At' L => mul t.1.2.length (row t.1) t.2.length :=
    mul_poly (Small.length (PolyTime.snd.comp PolyTime.fst)) (row_poly.comp PolyTime.fst) snd_small
  refine ((last_poly snd_small row_poly).listAppend
    (PolyTime.listFlatMap (tally_poly (letters_poly.comp row_poly)) h₂)).congr fun t => ?_
  rw [emit,tally_flat]

theorem bans_poly : PolyTime (@bans L _) :=
  (PolyTime.listFlatMap (tally_poly full_poly) emit_poly).congr fun l => by
    rw [bans,tally_flat]; rfl

theorem bans_bound : ∃ B : File L → ℕ, PolyBound B ∧
    ∀ l, ∀ p ∈ bans l, p.1 ≤ B l ∧ p.2.1 ≤ B l := by
  obtain ⟨c,hc⟩ := last_bound (L := L) snd_small row_poly
  obtain ⟨d,hd⟩ : PolyBound fun t : At' L => total (mulArgs t.1.2.length (row t.1) t.2.length) :=
    mul_bound (Small.length (PolyTime.snd.comp PolyTime.fst)) (row_poly.comp PolyTime.fst) snd_small
  obtain ⟨g,hg⟩ := (letters_poly.comp (row_poly (L := L))).sizeBound
  obtain ⟨f,hf⟩ := (full_poly (L := L)).sizeBound
  have hu (n : ℕ) : dsize (List.replicate n ()) = 2*n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,dsize_listCons,ih,dsize_unit]; omega
  let E := fun l : File L => dsize l + 2*(f*(dsize l+1)^f) + 2
  let I := fun l : File L => E l + 2*(g*(E l+1)^g) + 2
  have hE : PolyBound E := (PolyBound.dsize.add ((PolyBound.const 2).mul
    ((PolyBound.const f).mul ((PolyBound.dsize.add (PolyBound.const 1)).pow f)))).add
      (PolyBound.const 2)
  have hI : PolyBound I := (hE.add ((PolyBound.const 2).mul
    ((PolyBound.const g).mul ((hE.add (PolyBound.const 1)).pow g)))).add (PolyBound.const 2)
  refine ⟨fun l => c*(E l+1)^c + d*(I l+1)^d,
    ((PolyBound.const c).mul ((hE.add (PolyBound.const 1)).pow c)).add
      ((PolyBound.const d).mul ((hI.add (PolyBound.const 1)).pow d)),fun l p hp => ?_⟩
  obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp hp
  have he := List.mem_range.mp he
  let t : At L := (l,List.replicate e ())
  have hrow : (full l).getD e blank = row t := by simp [row,t]
  have ht : dsize t ≤ E l := by
    have h₁ := (length_lt_dsize (full l)).le.trans (hf l)
    rw [dsize_pair,hu]
    unfold E
    omega
  rw [hrow] at hp
  rcases List.mem_append.mp hp with hp | hp
  · have h := table_total _ _ p hp
    have b : total (lastArgs e (row t)) ≤ c*(E l+1)^c := by
      have := hc t
      simp only [t,List.length_replicate] at this
      exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ht) _))
    exact ⟨(h.1.trans b).trans (Nat.le_add_right _ _),(h.2.trans b).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp hp
    have hi := List.mem_range.mp hi
    let s : At' L := (t,List.replicate i ())
    have hs : dsize s ≤ I l := by
      have h₁ := (length_lt_dsize (letters (row t))).le.trans (hg t)
      have h₂ : g*(dsize t+1)^g ≤ g*(E l+1)^g := by gcongr
      rw [dsize_pair,hu]
      unfold I
      omega
    have h := table_total _ _ p hp
    have b : total (mulArgs e (row t) i) ≤ d*(I l+1)^d := by
      have := hd s
      simp only [s,t,List.length_replicate] at this
      exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hs) _))
    exact ⟨(h.1.trans b).trans (Nat.le_add_left _ _),(h.2.trans b).trans (Nat.le_add_left _ _)⟩

/-- The size of the printed comparison game is polynomial. -/
theorem volume_bound : PolyBound (@volume L _) := by
  obtain ⟨B,hB,hb⟩ := bans_bound (L := L)
  obtain ⟨g,hg⟩ := (letters_poly (L := L)).sizeBound
  have hF := (full_poly (L := L)).sizeBound
  have h : PolyBound fun l : File L => (dsize (bans l)*(2*B l)+1) +
      (dsize (full l)*(g*(dsize (full l)+1)^g)+1) + dsize (full l) :=
    (((bans_poly.sizeBound.mul ((PolyBound.const 2).mul hB)).add (PolyBound.const 1)).add
      ((hF.mul ((PolyBound.const g).mul ((hF.add (PolyBound.const 1)).pow g))).add
        (PolyBound.const 1))).add hF
  have sums {X : Type} (l : List X) (f : X → ℕ) (B : ℕ) (hf : ∀ x ∈ l, f x ≤ B) :
      (l.map f).sum ≤ l.length*B := by
    simpa using List.sum_le_card_nsmul (l.map f) B (by simpa using hf)
  refine h.mono fun l => ?_
  have h₁ : Grid.size (bans l) ≤ dsize (bans l)*(2*B l)+1 :=
    Nat.succ_le_succ ((sums (bans l) _ (2*B l) fun p hp => by
      have := hb l p hp; omega).trans (Nat.mul_le_mul_right _ (length_lt_dsize _).le))
  have h₂ : width l ≤ dsize (full l)*(g*(dsize (full l)+1)^g) :=
    (sums (full l) _ (g*(dsize (full l)+1)^g) fun e he =>
      (length_lt_dsize _).le.trans ((hg e).trans (by
        have := (dsize_lt_of_mem he).le
        gcongr))).trans (Nat.mul_le_mul_right _ (length_lt_dsize _).le)
  have h₃ := (length_lt_dsize (full l)).le
  unfold volume
  omega
end Bans

end FiniteModules.Poly
