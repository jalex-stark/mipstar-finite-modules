import Support.VanishWords

/-! Parity, matching, and edge tests on good contexts. All comparisons
are of binary functions of the outcomes modulo vanishing error. -/
noncomputable section
namespace Vanish.Probe
open Filter Gadget
variable {ι : Type} {f : Vanish.Gauge ι} {d : ι → ℕ} (A : Type)

def pair (x y : Limit f d) :=
  ∃ (c : Context f d A) (a b : A → Bool), c.val a = x ∧ c.val b = y

def triple (n : Bool) (x y z : Limit f d) :=
  ∃ (c r : Context f d A) (a b g : A → Bool),
    c.val a = x ∧ c.val b = y ∧ c.val g = z ∧
    c.val (Context.parity a b g) = r.val (fun _ => n)

def square (x y : Limit f d) :=
  ∃ b c u v r s t : Limit f d, triple A false x b u ∧ triple A false c y v ∧
    triple A false r s t ∧ triple A false x c r ∧ triple A false b y s ∧ triple A true u v t

variable {A} {x y z : Limit f d} {n : Bool}
theorem pair.read (h : pair A x y) : Commute x y := by
  obtain ⟨c,a,b,rfl,rfl⟩ := h
  exact c.commute a b

theorem triple.read (h : triple A n x y z) : Line n x y z := by
  obtain ⟨c,r,a,b,g,rfl,rfl,rfl,e⟩ := h
  exact c.line a b g n r e

theorem square.read (h : square A x y) : Square x y := by
  obtain ⟨b,c,u,v,r,s,t,e₁,e₂,e₃,e₄,e₅,e₆⟩ := h
  exact ⟨b,c,u,v,r,s,t,e₁.read,e₂.read,e₃.read,e₄.read,e₅.read,e₆.read⟩

variable (c : Context f d A) (v : A → Site)

def matchAt (s : Site) (F : Limit f d) :=
  (∃ (r : Context f d A) (a : A → Bool), r.val a = F) ∧
    ∀ b, if bit b s = 0 then pair A ((c.coordinates v).Z b) F
         else square A ((c.coordinates v).Z b) F

def same (i j : Site) (F G : Limit f d) :=
  ∃ (l r : Context f d A) (s a t b : A → Bool),
    l.val a = F ∧ r.val b = G ∧ l.val s = c.val (Context.pair v i j) ∧
    r.val t = c.val (Context.pair v i j) ∧ l.val (Context.select s a) = r.val (Context.select t b)

def tri (n : Bool) (i j k : Site) (F G H : Limit f d) :=
  ∃ a b e, matchAt c v (i+j) a ∧ matchAt c v (j+k) b ∧ matchAt c v (i+k) e ∧
    triple A n a b e ∧ same c v i j a F ∧ same c v j k b G ∧ same c v i k e H

variable {c v} {i j k : Site}
theorem matchAt.read (h : matchAt c v i x) : (c.coordinates v).MatchTest i x := by
  obtain ⟨⟨r,a,rfl⟩,e⟩ := h
  refine ⟨r.hermitian _,fun b => ?_⟩
  specialize e b
  unfold Test
  split at e
  · rw [if_pos (by assumption)]; exact e.read
  · rw [if_neg (by assumption)]; exact e.read

theorem same.read (h : same c v i j x y) (ij : i ≠ j) :
    ((c.coordinates v).p i + (c.coordinates v).p j)*x =
      ((c.coordinates v).p i + (c.coordinates v).p j)*y := by
  obtain ⟨l,r,s,a,t,b,rfl,rfl,hl,hr,he⟩ := h
  exact c.compare_pair v l r ij s a t b hl hr he

theorem tri.read (h : tri c v n i j k x y z) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    (c.coordinates v).Triangle n i j k x y z := by
  obtain ⟨a,b,e,ha,hb,he,t,u,w,m⟩ := h
  exact ⟨a,b,e,ha.read,hb.read,he.read,t.read,u.read ij,w.read jk,m.read ik⟩

end Vanish.Probe
