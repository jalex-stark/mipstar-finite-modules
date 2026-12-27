import Support.Sec7.Certificate

/-! Relations sufficient for the spectral certificate. The two
axes may commute, and the center is allowed to collapse. -/
namespace RootSOS

def Pair {K G : Type} [Field K] [Group G] (x y : K → G) : Prop :=
  (∀ a b, x a * y b = y b * x a) ∨
    ∃ z : K → G, (∀ a b, z (a+b) = z a * z b) ∧
      (∀ a b, z a * x b = x b * z a) ∧ (∀ a b, z a * y b = y b * z a) ∧
      (∀ a b, x a * y b = z (a*b) * (y b * x a))

end RootSOS
