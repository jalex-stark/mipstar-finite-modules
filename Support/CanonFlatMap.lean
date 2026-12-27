import Support.GadgetEndpoint

/-! Functoriality of the whole finite multiplication gadget under
unital star-preserving ring maps. This transports the auxiliary
witnesses as well as the shared labels and the coordinates. -/
namespace Canon.Map
open Gadget
variable {R S : Type*} [Ring R] [Ring S] (g : R →+* S)

lemma mask {p q F G : R} (h : (p+q)*F = (p+q)*G) :
    (g p + g q)*g F = (g p + g q)*g G := by
  rw [← map_add,← map_mul,h,map_mul]

lemma pol_map (k : Bit) (x : R) : g (pol k x) = pol k (g x) := by
  unfold pol; split <;> simp

lemma edge {L : Type*} (X : Site → R) (U : L → Site → Site → R)
    (i j : Site) (a : Term L) :
    Term.edge (g ∘ X) (fun l i j => g (U l i j)) i j a =
      g (Term.edge X U i j a) := by cases a <;> rfl

variable [StarRing R] [StarRing S] (hs : ∀ x, g (star x) = star (g x))
include hs
variable {a b d : R}

lemma obs (h : Obs a) : Obs (g a) :=
  ⟨by rw [← map_mul,h.sq,map_one],by rw [← hs,h.sa]⟩

lemma line {n : Bool} (h : Line n a b d) : Line n (g a) (g b) (g d) := by
  apply Line.make (obs g hs h.first) (obs g hs h.second) (h.ab.map g)
  rw [← map_mul,h.eq]
  cases n <;> simp [twist]

lemma square (h : Square a d) : Square (g a) (g d) := by
  obtain ⟨b,c,u,v,x,y,z,h₁,h₂,h₃,k₁,k₂,k₃⟩ := h
  exact ⟨g b,g c,g u,g v,g x,g y,g z,line g hs h₁,line g hs h₂,line g hs h₃,
    line g hs k₁,line g hs k₂,line g hs k₃⟩

lemma test {s : Bit} (h : Test s a d) : Test s (g a) (g d) := by
  unfold Test at h ⊢
  split
  · exact (show Commute a d from by rwa [if_pos (by assumption)] at h).map g
  · exact square g hs (by rwa [if_neg (by assumption)] at h)

def coordinates (c : Coordinates R) : Coordinates S where
  p i := g (c.p i)
  Z b := g (c.Z b)
  sa i := by rw [← hs,c.sa]
  idemp i := by rw [← map_mul,c.idemp]
  orth i j h := by rw [← map_mul,c.orth _ _ h,map_zero]
  total := by rw [← map_sum,c.total,map_one]
  obs b := obs g hs (c.obs b)
  eigen b i := by rw [← map_mul,c.eigen,pol_map]

variable {c : Coordinates R} {X : Site → R}

lemma matching {s : Site} (h : c.MatchTest s a) :
    (coordinates g hs c).MatchTest s (g a) :=
  ⟨obs g hs h.1,fun b => test g hs (h.2 b)⟩

lemma common (h : c.Common X) : (coordinates g hs c).Common (g ∘ X) :=
  ⟨by simp [h.zero],line g hs h.triple, fun i hi => matching g hs (h.matchAt i hi)⟩

lemma triangle {n : Bool} {i j k : Site} (h : c.Triangle n i j k a b d) :
    (coordinates g hs c).Triangle n i j k (g a) (g b) (g d) := by
  obtain ⟨A,B,C,hA,hB,hC,l,e₁,e₂,e₃⟩ := h
  exact ⟨g A,g B,g C,matching g hs hA,matching g hs hB,matching g hs hC,line g hs l,
    mask g e₁,mask g e₂,mask g e₃⟩

lemma label {U : Site → Site → R} (h : c.Label X U) :
    (coordinates g hs c).Label (g ∘ X) (fun i j => g (U i j)) :=
  ⟨fun i j a => matching g hs (h.atEdge i j a),
   fun i j k a b d => triangle g hs (h.right i j k a b d),
   fun i j k a b d => triangle g hs (h.left i j k a b d)⟩

theorem checks {E L : Type*} {q : E → Equation L}
    {U : L → Site → Site → R} (h : Checks q c X U) :
    Checks q (coordinates g hs c) (g ∘ X) (fun l i j => g (U l i j)) := by
  refine ⟨common g hs h.common,fun l => label g hs (h.labels l),?_⟩
  intro e
  rw [edge,edge,edge]
  exact triangle g hs (h.tests e)

end Canon.Map
