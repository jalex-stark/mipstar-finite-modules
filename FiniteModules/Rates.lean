import Support.Sec7.Smooth

/-! The quotient used for the comparison compiler needs an ideal stable
under multiplication by any power of the chosen scale. -/
namespace Sec7.Smooth
open Filter Topology
variable {ι : Type*} {f : Filter ι} {k : ι → ℕ} {a b : ι → ℝ}

theorem Rapid.limit (ha : Rapid f k a) : Tendsto a f (𝓝 0) := by
  simpa only [pow_zero,one_mul] using ha 0

theorem Rapid.zero : Rapid f k (fun _ => 0) := by
  intro j
  simp only [mul_zero]
  exact tendsto_const_nhds

theorem Rapid.mul_const (ha : Rapid f k a) (c : ℝ) :
    Rapid f k (fun i => a i * c) := by
  intro j
  simpa only [mul_assoc,zero_mul] using (ha j).mul_const c

theorem Rapid.const_mul (ha : Rapid f k a) (c : ℝ) :
    Rapid f k (fun i => c * a i) := by
  simpa only [mul_comm c] using ha.mul_const c

theorem Rapid.square (ha : Rapid f k a) : Rapid f k (fun i => a i ^ 2) := by
  intro j
  simpa only [pow_two,mul_assoc,zero_mul] using (ha j).mul ha.limit

theorem Rapid.congr (ha : Rapid f k a) (h : ∀ i, a i = b i) : Rapid f k b :=
  funext h ▸ ha

theorem Rapid.times_pow (ha : Rapid f k a) (s : ℕ) :
    Rapid f k (fun i => (k i : ℝ) ^ s * a i) := by
  intro j
  simpa only [pow_add,mul_assoc] using ha (j+s)

theorem Rapid.times (ha : Rapid f k a) : Rapid f k (fun i => (k i : ℝ) * a i) := by
  simpa only [pow_one] using ha.times_pow 1

theorem rapid_squeeze (hn : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ b i) (hb : Rapid f k b) :
    Rapid f k a := hb.of_le hn h

end Sec7.Smooth

namespace Vanish
abbrev Gauge (ι : Type) := Filter ι × (ι → ℕ)
abbrev Decays {ι : Type} (x : ι → ℝ) (f : Gauge ι) := Sec7.Smooth.Rapid f.1 f.2 x
end Vanish
