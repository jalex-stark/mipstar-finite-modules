import Support.ImproveTail
import Support.Pieces

/-!
Uniform finite correction for any filter. The selected samples, the actual
defect tests and the monomial equations here are those in Sec5.Selected.
-/
noncomputable section
open Filter Topology Sec4.Characters Sec5 Sec5.Selected Sec5.Tables RankTail
namespace Improve
variable {ι G C B D S O : Type} [Fintype G] {m : ℕ} {f : Filter ι}
    {q : ι → Sample G} {ξ ε η : ι → ℝ}

theorem extra_zero (G : Type) [Fintype G] (m : ℕ) (h b : ℝ)
    (hx : Tendsto ξ f (𝓝 0)) (he : Tendsto ε f (𝓝 0)) :
    Tendsto (fun i => extra G m h b (ξ i) (ε i)) f (𝓝 0) := by
  have aux {u : ι → ℝ} (hu : Tendsto u f (𝓝 0)) :
      Tendsto (fun i => |remainder G h b (ξ i) (u i)|) f (𝓝 0) := by
    have t := (((((hu.const_mul 129).div_const b).const_mul
      ((1024:ℝ)/3 * Fintype.card G)).add hx).div_const (h/2)).abs
    simpa [remainder] using t
  have t := he.const_mul (N m)
  rw [mul_zero] at t
  have t' := t.const_mul 2
  rw [mul_zero] at t'
  simpa only [extra, zero_add] using (aux t).add (aux t')

theorem slack_zero (n M H : ℝ) (he : Tendsto η f (𝓝 0)) (ht : Tendsto ε f (𝓝 0)) :
    Tendsto (fun i => slack n M H (η i) (ε i)) f (𝓝 0) := by
  have ht' := ht.const_mul 2
  have hn := he.const_mul n
  have off := ((((ht'.add hn).const_mul M).add (hn.const_mul H)).add he).const_mul 3
  simpa only [slack,offset,zero_add,mul_zero] using (off.add (he.const_mul 4)).add ht'

variable [Fintype C] [Fintype B] {R : Rules (V m) C B D (G ⊕ G)}
  {d : S → Fin m → D} {rrel : O → List S × Option (List S)}

/-- The algebraic conditions on fixed words only. -/
structure Algebra (f : Filter ι) (R : Rules (V m) C B D (G ⊕ G)) (d : S → Fin m → D)
    (rrel : O → List S × Option (List S)) (q : ι → Sample G) : Prop where
  stable : ∀ s x, Good f (fun i => cost R (q i)) x →
    Good f (fun i => cost R (q i)) (fun i => op R d (q i) s (x i))
  laws : ∀ l x, Good f (fun i => cost R (q i)) x →
    Near f (fun i => eval (op R d (q i)) (rrel l).1 (x i))
      (fun i => Sec5.rhs (op R d (q i)) 0 (rrel l).2 (x i))

/-- Prove the earlier endpoint's full finite data from graph expansion and
the projection, geometry and purely algebraic hypotheses. -/
theorem finite_data {M H h b : ℝ}
    (J : ∀ i, Family m (q i) → Family m (q i))
    (K : ∀ i, Coordinates (q i) m)
    (hm : 1 ≤ m) (hh : 0 < h) (hb : 0 < b) (hb' : 72 ≤ N m * b^2)
    (hM : 0 ≤ M) (hH : 0 ≤ H)
    (ha : rate G h b ≤ 1/2) (hc : 6*M*rate G h b ≤ 1/2)
    (hx : Tendsto ξ f (𝓝 0)) (he : Tendsto ε f (𝓝 0)) (ht : Tendsto η f (𝓝 0))
    (hne : ∀ i, 0 ≤ ε i) (hnt : ∀ i, 0 ≤ η i)
    (expand : ∀ᶠ i in f, expands (q i) h (ξ i))
    (moves : ∀ i x, Moves (K i) (J i x) (ε i))
    (project : ∀ i, Projection chi R (Sec7.BinTransport.permutations (q i).τ)
      (J i) M H (η i))
    (alg : Algebra f R d rrel q) :
    Nonempty (FiniteData f R d rrel q) := by
  have hp := RankTail.pos m
  let θ := fun i => extra G m h b (ξ i) (ε i)
  refine ⟨{
    Z := fun i => Image (J i)
    E := fun _ y => eps y.val
    J := fun i => pick (J i)
    U := fun _ => Image.val
    base := fun i => pick (J i) 0
    δ := 1 / 10000
    r := 1 / 64
    K := factor (N m) M H
    η := fun i => slack (N m) M H (η i) (θ i)
    small := ?_
    cutoff := by norm_num
    slack := by norm_num
    mult := by unfold factor; positivity
    vanishes := slack_zero (N m) M H ht (extra_zero G m h b hx he)
    nn := ?_
    estimates := ?_
    stable := alg.stable
    laws := alg.laws }⟩
  · intro i
    change eps (J i 0) ≤ _
    rw [(project i).zero]
    refine eps_le _ fun v w => ?_
    change Sec5.Tables.err (q i).P (fun _ => false) (fun _ => false) ≤ _
    rw [err_self]
    norm_num
  · intro i
    have hθ : 0 ≤ θ i := extra_nn _ _ _ _ _ _
    have hη := hnt i
    unfold slack offset
    positivity
  · exact expand.mono fun i h₀ => piece_bounds (K i) hm hh (hne i) hb hb' h₀
      (moves i) (project i) hM hH (hnt i) ha hc

end Improve
