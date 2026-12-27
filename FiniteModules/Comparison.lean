import FiniteModules.Grid
import FiniteModules.Forbidden
import FiniteModules.Reduction

/-! The restriction and extension of POVMs share the same two numberings.
The upper bound permits padding. Only names actually participating in a
failed test have to lie inside the table. -/
noncomputable section
namespace FiniteModules.Comparison
open Forbidden MIPStar
variable {Q A Ω : Type} [Fintype A] [Fintype Ω]

def Lists (G : Play.Game Q A Ω) (enc : Q → ℕ) (label : A ≃ Fin 8) (v : List Play) :=
  ∀ z, z ∈ v ↔ ∃ q r a b, z = (enc q,enc r,(label a).val,(label b).val) ∧
    forbidden G q r a b

variable {G : Play.Game Q A Ω} {enc : Q → ℕ} {label : A ≃ Fin 8} {v : List Play}

def number (v : List Play) (enc : Q → ℕ) (q : Q) : Fin (Grid.size v) :=
  if h : enc q < Grid.size v then ⟨enc q,h⟩ else ⟨0,by unfold Grid.size; omega⟩

theorem restrict (lists : Lists G enc label v) {d e : ℕ} (s : Strategy (Grid.game v) d e) :
    (Tensor.pull (number v enc) label s).loss G ≤
      (Fintype.card A : ℝ)^2 * ((Grid.size v : ℝ)^2 * loss (C:=Grid.game v) s) := by
  have hn : 0 ≤ loss (C:=Grid.game v) s :=
    sub_nonneg.mpr ((Grid.game v).toGame.winProb_le_one s.corr_isProb)
  apply upper _ _ (by positivity)
  intro q r a b h
  have mem := (lists _).mpr ⟨q,r,a,b,rfl,h⟩
  have bounds := Grid.big v mem
  rw [Tensor.pull_joint]
  apply Grid.entry _ _ s.corr_isProb
  simp only [number,dif_pos (show enc q < Grid.size v from bounds.1),
    dif_pos (show enc r < Grid.size v from bounds.2)]
  exact mem

theorem extend [Fintype Q] [Nonempty Q] (lists : Lists G enc label v)
    (inj : Function.Injective enc) (pos : ∀ t, 0 < G.μ t)
    {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (s : Play.State Q A n m) (hs : s.loss G = 0) : Perfect (Grid.game v) := by
  let g := fun x : Fin (Grid.size v) => Function.invFun enc x.val
  let S := Tensor.push g label s
  have H : (Grid.game v).toGame.winProb S.corr = 1 := by
    apply Grid.win _ _ S.corr_isProb
    intro x y i j h
    obtain ⟨q,r,a,b,eq,bad⟩ := (lists _).mp h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨hx,hy,hi,hj⟩ := eq
    have eqi : i = label a := Fin.ext hi
    have eqj : j = label b := Fin.ext hj
    have l := Function.leftInverse_invFun inj
    unfold S
    rw [Tensor.push_joint,show g x = q from (congrArg _ hx).trans (l _),
      show g y = r from (congrArg _ hy).trans (l _),eqi,eqj,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact Forbidden.perfect G s pos hs bad
  refine ⟨_,_,S.reindex (Fintype.equivFin n) (Fintype.equivFin m),?_⟩
  rw [QStrategy.corr_reindex]
  exact H

end FiniteModules.Comparison
