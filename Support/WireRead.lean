import Support.WireBoard
noncomputable section
namespace Wire
open Filter Vanish Code Joint Gadget
variable {ι P L : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}
abbrev Ctx (f : Vanish.Gauge ι) (d : ι → ℕ) := Context f d A
def view (c : Ctx f d) : Wire.Bit → Limit f d := c.val

namespace Readout
variable {p : P → Ctx f d} {x y z : Pin P} {w : Bool} {o : P} {i j k : Site}

lemma pair (h : (two x y).Pass view p) :
    Probe.pair A (get view p x) (get view p y) := by
  obtain ⟨t,hh⟩ := (pass_two ..).mp h
  exact ⟨t,a,b,hh⟩

lemma triple (h : (three w x y z).Pass view p) :
    Probe.triple A w (get view p x) (get view p y) (get view p z) := by
  obtain ⟨t,hh⟩ := (pass_three ..).mp h
  exact ⟨t,t,a,b,g,hh⟩

lemma square (h : (Wire.square x y).Pass view p) :
    Probe.square A (get view p x) (get view p y) := by
  rw [Wire.square,pass_hide] at h
  obtain ⟨s,h⟩ := h
  simp only [pass_both] at h
  obtain ⟨u,v,r,l,m,n⟩ := h
  exact ⟨view (s 0) a,view (s 1) a,view (s 2) a,view (s 3) a,view (s 4) a,
    view (s 5) a,view (s 6) a,triple u,triple v,triple r,triple l,triple m,triple n⟩

lemma matchAt (h : (Wire.matchAt o i x).Pass view p) :
    Probe.matchAt (p o) Prod.fst i (get view p x) := by
  refine ⟨⟨p x.1,x.2,rfl⟩,fun t => ?_⟩
  have e := (pass_many ..).mp h t
  unfold check at e
  split at e
  · rw [if_pos (by assumption)]; exact pair e
  · rw [if_neg (by assumption)]; exact square e

lemma same (h : (equalOn (mask o i j) x y).Pass view p) :
    Probe.same (p o) Prod.fst i j (get view p x) (get view p y) := by
  obtain ⟨l,r,hl,hx,hr,hy,he⟩ := (pass_equalOn ..).mp h
  exact ⟨l,r,a,b,a,b,hx,hy,hl,hr,he⟩

lemma tri (h : (triangle o w i j k x y z).Pass view p) :
    Probe.tri (p o) Prod.fst w i j k (get view p x) (get view p y) (get view p z) := by
  rw [triangle,pass_hide] at h
  obtain ⟨s,h⟩ := h
  simp only [pass_both] at h
  obtain ⟨u,v,r,l,m,n,t⟩ := h
  exact ⟨view (s 0) a,view (s 1) a,view (s 2) a,matchAt u,matchAt v,matchAt r,
    triple l,same m,same n,same t⟩

theorem tests [Fintype L] (q : Equation L) (ports : Port L → Ctx f d)
    (h : (board q).Pass view ports) :
    Probe.Tests (fun _ : Unit => q) (ports root) Prod.fst (X view ports) (U view ports) := by
  simp only [board,common,store,moves,pass_both,pass_many,pass_link] at h
  obtain ⟨⟨zero,xyz,shift⟩,labels,test⟩ := h
  refine ⟨zero,triple xyz,fun s hs => matchAt (shift ⟨s,hs⟩),?_,?_,?_,?_⟩
  · exact fun l a b ab => matchAt ((labels l).1 ⟨(a,b),ab⟩)
  · exact fun l a b t ab bt at' => tri (((labels l).2 ⟨(a,b,t),ab,bt,at'⟩).1)
  · exact fun l a b t ab bt at' => tri (((labels l).2 ⟨(a,b,t),ab,bt,at'⟩).2)
  · intro _
    have e := tri test
    simp only [read_edge] at e
    exact e

end Readout
end Wire
