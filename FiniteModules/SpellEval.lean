import FiniteModules.Spelling

/-! Interpretation of the literal recipes in the block models. -/
noncomputable section
namespace FiniteModules.Spelling
open Elementary Blocks
open Sec5.Linearize (K Presented monomial freeWord)
open Improve.Bit.Canonical (Letter coeff)
attribute [local simp] α β ζ last top
variable {m : ℕ} {O S F R : Type} [Ring R] [Algebra K R] [Field F] [Algebra F R]
    {eqs : O → List S × Option (List S)} (φ : Presented eqs →+* R)

abbrev U (F : Type) [Field F] [Algebra F R] (m : ℕ) := axesMap (F := F) φ m
abbrev value (w : List S) := φ (monomial eqs w)

omit [Algebra K R] in
lemma value_nil : value φ [] = 1 := by simp [value,monomial,freeWord]
omit [Algebra K R] in
lemma value_cons (s : S) (w : List S) :
    value φ (s::w) = φ (coeff eqs (some s)) * value φ w := by
  simp [value,coeff,monomial,freeWord]

omit [Algebra K R] in
lemma value_opt (s : Option S) : value φ s.toList = φ (coeff eqs s) := by
  rw [Elementary.same_coeff]
  rfl

omit [Field F] [Algebra F R] in
lemma transport (u : H m S F → UnitMat (Space m) R) {i j k : Space m}
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) {x y : Script m S F} {a b : R}
    (hx : eval u x = t i j a) (hy : eval u y = t j k b) :
    eval u (comm x y) = t i k (a*b) :=
  (comm_eval u hx hy (Blocks.self_inv _ _ _) (Blocks.self_inv _ _ _)).trans
    (Elementary.comm ij jk ik a b)

omit [Algebra K R] in
lemma A_val (i : Fin m) (a : F) :
    eval (U φ F m) (single (A i,a)) = t (top i) α (algebraMap F R a) := by
  simp [U,axesMap,root,src,dst,A,factor]

omit [Algebra K R] in
lemma B_val : eval (U φ F m) (single (B,1)) = t α β 1 := by
  simp [U,axesMap,root,src,dst,B,factor]

omit [Algebra K R] in
lemma C_val : eval (U φ F m) (single (C,1)) = t β ζ 1 := by
  simp [U,axesMap,root,src,dst,C,factor]

omit [Algebra K R] in
lemma D_val (s : Option S) : eval (U φ F m) (single (D s,1)) = t ζ α (φ (coeff eqs s)) := by
  simp [U,axesMap,root,src,dst,D,factor]

omit [Algebra K R] in
lemma E_val : eval (U φ F m) (single (E,1)) = t ζ last 1 := by
  simp [U,axesMap,root,src,dst,E,factor]

lemma az_val : eval (U φ F m) az = t α ζ 1 := by
  rw [az,transport _ (by simp) (by simp) (by simp) (B_val φ) (C_val φ),one_mul]

lemma mid_val (w : List S) : eval (U φ F m) (mid w) = t ζ α (value φ w) := by
  induction w with
  | nil => rw [mid,D_val,value_nil,coeff,map_one]
  | cons s w ih =>
    have h₁ := transport (U φ F m) (by simp) (by simp) (by simp) (D_val φ (some s)) (B_val φ)
    have h₂ := transport (U φ F m) (by simp) (by simp) (by simp) (C_val φ) ih
    rw [mid,transport _ (by simp) (by simp) (by simp) h₁ h₂,mul_one,one_mul,value_cons]

lemma start_val (i : Fin m) (a : F) (w : List S) : eval (U φ F m) (start i a w) =
    t (top i) α (algebraMap F R a * value φ w) := by
  have h₁ := transport (U φ F m) (by simp) (by simp) (by simp)
    (A_val φ i a) (az_val φ)
  rw [start,transport _ (by simp) (by simp) (by simp) h₁ (mid_val φ w),mul_one]

lemma finish_val (i : Fin m) (w : List S) :
    eval (U φ F m) (finish i w) = t (top i) last (value φ w) := by
  have h₁ := transport (U φ F m) (by simp) (by simp) (by simp)
    (start_val φ i 1 w) (az_val φ)
  rw [finish,transport _ (by simp) (by simp) (by simp) h₁ (E_val φ),
    map_one,one_mul,mul_one,mul_one]

lemma top_ne {i j : Fin m} (ij : i ≠ j) : top i ≠ top j := fun e => ij (Sum.inl.inj e)

lemma axis_self (u : H m S F) : (U φ F m u)⁻¹ = U φ F m u :=
  Blocks.self_inv _ _ _

lemma ambient_self (s : Letter m S) : (ambient φ m s)⁻¹ = ambient φ m s :=
  Blocks.self_inv _ _ _

lemma normalized (s : Letter m S) (u : H m S F) :
    (ambient φ m s)⁻¹ * U φ F m u * ambient φ m s =
      eval (U φ F m) (normalize s u) := by
  have e (u : H m S F) (h : src u.1 ≠ top s.1.val.2) :
      (ambient φ m s)⁻¹ * U φ F m u * ambient φ m s = U φ F m u := by
    have ht : top s.1.val.1 ≠ dst u.1 := by
      rcases u with ⟨i|v|v|t|v,a⟩ <;> simp [dst,top,α,β,ζ,last]
    have hc : U φ F m u * ambient φ m s = ambient φ m s * U φ F m u :=
      Elementary.disjoint (apart u.1) (top_ne s.1.property) h ht.symm _ _
    rw [mul_assoc,hc,inv_mul_cancel_left]
  rcases u with ⟨i|d,a⟩
  · by_cases h : s.1.val.2 = i
    · subst i
      simp only [normalize,if_true]
      rw [append,start_val,value_opt,one,ambient_self]
      have hA := A_val φ s.1.val.2 a
      rw [one] at hA
      change ambient φ m s * U φ F m (A s.1.val.2,a) * ambient φ m s = _
      rw [hA]
      unfold ambient
      have e₁ : top s.1.val.2 ≠ α := by simp [top,α]
      have e₂ : top s.1.val.1 ≠ α := by simp [top,α]
      have commutativity := (Algebra.commutes (R := F) a (φ (coeff eqs s.2))).symm
      rw [Elementary.chain (top_ne s.1.property) e₁ e₂,commutativity,mul_assoc,mul_assoc,
        ← Elementary.add (top_ne s.1.property),Blocks.twice,Elementary.zero,mul_one]
    · simp only [normalize,if_neg h,one]
      exact e _ (top_ne (Ne.symm h))
  · simp only [normalize,one]
    apply e
    rcases d with d|d|d <;> simp [src,top,α,β,ζ]

end FiniteModules.Spelling
