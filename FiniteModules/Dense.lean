import LeanMipstar.Game.Defs

/-! Enumerate a deterministic predicate and one nonnegative integer multiplicity
per in-range question pair. This keeps CGame's list semantics explicit. -/
namespace FiniteModules
open MIPStar

abbrev Questions := ℕ × ℕ
abbrev Play := ℕ × ℕ × ℕ × ℕ

def dense (x y a b : ℕ) (weight : Questions → ℕ) (accept : Play → Bool) : CGame where
  nX := x
  nY := y
  nA := a
  nB := b
  weights := ((List.range x).product (List.range y)).map fun p => (p.1, p.2, weight p)
  wins := ((List.range x).product ((List.range y).product
    ((List.range a).product (List.range b)))).filter accept

lemma filter_one {α : Type} (p : α → Bool) (z : α) (hp : ∀ a, p a ↔ a = z)
    (l : List α) (hd : l.Nodup) (hz : z ∈ l) : l.filter p = [z] := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp hd
    rw [List.filter_cons]
    by_cases h : a = z
    · subst a
      rw [if_pos ((hp _).mpr rfl)]
      have ht : l.filter p = [] := List.filter_eq_nil_iff.mpr fun i hi he =>
        hne ((hp i).mp he ▸ hi)
      rw [ht]
    · rw [if_neg (mt (hp _).mp h)]
      exact ih hd ((List.mem_cons.mp hz).resolve_left (Ne.symm h))

variable {x y a b : ℕ} (w : Questions → ℕ) (v : Play → Bool)

theorem dense_weight (a b : ℕ) (i : Fin x) (j : Fin y) :
    (dense x y a b w v).weight i j = w (i,j) := by
  unfold CGame.weight
  dsimp only [dense]
  have hd : ((List.range x).product (List.range y)).Nodup :=
    List.nodup_range.product List.nodup_range
  rw [List.filter_map, filter_one _ (i.val,j.val) _ _ hd (by simp)]
  · rfl
  · intro p
    simp [Prod.ext_iff]

theorem dense_accept (i : Fin x) (j : Fin y) (s : Fin a) (t : Fin b) :
    (dense x y a b w v).toGame.V i j s t = v (i,j,s,t) := by
  simp [CGame.toGame, dense]

namespace Effective
open Primrec
variable {T U Z : Type} [Primcodable T] [Primcodable U] [Primcodable Z]

lemma listProduct {l : T → List U} {r : T → List Z} (hl : Primrec l) (hr : Primrec r) :
    Primrec (fun t => (l t).product (r t)) := by
  refine list_flatMap (g := fun t u => (r t).map (fun z => (u,z))) hl (.mk ?_)
  refine list_map (g := fun (p : T × U) (z : Z) => (p.2,z)) (hr.comp fst) (.mk ?_)
  exact (snd.comp fst).pair snd

lemma listFilter {l : T → List U} {p : T → U → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun t => (l t).filter (p t)) := by
  have hc : Primrec₂ (fun t (u : U) => cond (p t u) [u] []) :=
    (Primrec.cond (hp.comp fst snd) (list_cons.comp snd (const [])) (const [])).to₂
  apply (list_flatMap hl hc).of_eq
  intro t
  induction l t with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases p t u <;> simp [ih]

theorem dense_primrec {nx ny na nb : T → ℕ} {weight : T → Questions → ℕ}
    {accept : T → Play → Bool} (hx : Primrec nx) (hy : Primrec ny)
    (ha : Primrec na) (hb : Primrec nb) (hw : Primrec₂ weight) (hv : Primrec₂ accept) :
    Primrec (fun t => dense (nx t) (ny t) (na t) (nb t) (weight t) (accept t)) := by
  have hl := listProduct (list_range.comp hx) (list_range.comp hy)
  have hr := listProduct (list_range.comp hx) (listProduct (list_range.comp hy)
    (listProduct (list_range.comp ha) (list_range.comp hb)))
  have hc : Primrec₂ (fun t (q : Questions) => (q.1, q.2, weight t q)) :=
    ((fst.comp snd).pair ((snd.comp snd).pair (hw.comp fst snd))).to₂
  apply (Primrec.of_equiv_iff CGame.equivProd).mp
  exact hx.pair (hy.pair (ha.pair (hb.pair ((list_map hl hc).pair (listFilter hr hv)))))

end Effective
end FiniteModules
