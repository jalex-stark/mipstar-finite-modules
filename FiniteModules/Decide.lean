import LeanMipstar.Language.Sampler

/-! One decision program for a polynomial-time test that reads only a
polynomial prefix of each message. -/
namespace FiniteModules.Poly
open MIPStar MIPStar.Machine MIPStar.Machine.Prog MIPStar.Diagonal MIPStar.Language Function

private def start : Prog := moveRev 0 6 ;; serializeRev 6 5

private def startState (σ : Store) := update (update σ 0 []) 5 (toDat (σ 0)).ser

private theorem run_start (σ : Store) (h5 : σ 5 = []) (h6 : σ 6 = []) :
    Runs start σ (startState σ) (15 * (σ 0).length + 3) := by
  refine ((runs_moveRev (r := 0) (s := 6) (by decide) σ).seq
    (runs_serializeRev (r := 6) (d := 5) (by decide) _)).of_eq ?_ ?_
  · unfold startState; prog_ext
  · simp [h6]; omega

private theorem empty_high {z x y a b : Word} {i : ℕ} (hi : 5 ≤ i) :
    (init (raw z x y a b)).st i = [] := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  rfl

theorem decider (J : Input Word → Bool) (hJ : PolyTime J) (k c₀ : ℕ)
    (clip : ∀ z x y a b L, (timer k z).length ≤ L →
      J (x.take L,y.take L,a.take L,b.take L,z) = J (x,y,a,b,z)) :
    ∃ (D : Flat) (c : ℕ), c₀ ≤ c ∧ ∀ z x y a b,
      HaltsWithin D (init (raw z x y a b)) (timer c z).length ∧
      (Accepts D (raw z x y a b) ↔ J (x,y,a,b,z) = true) := by
  obtain ⟨p, d, hp⟩ := test_program (polyTime_timer k) hJ
  have hb : PolyBound fun z : Word => 15 * z.length + 3 + d * (dsize z + 1) ^ d :=
    (((PolyBound.const 15).mul (PolyBound.dsize.mono (fun z => (length_lt_dsize z).le))).add
      (PolyBound.const 3)).add ⟨d, fun _ => le_rfl⟩
  obtain ⟨c, hc⟩ := raw_bound hb
  refine ⟨compile (start ;; p), c+c₀, Nat.le_add_left _ _, ?_⟩
  intro z x y a b
  let σ := (init (raw z x y a b)).st
  have he : ∀ r ≥ 6, startState σ r = [] := by
    intro i hi
    exact (update_of_ne (show i ≠ 5 by omega) _ _).trans
      ((update_of_ne (show i ≠ 0 by omega) _ _).trans (empty_high (by omega)))
  obtain ⟨τ, ht, ho⟩ := hp z (startState σ) (by simp [startState]) (update_self ..) he
  obtain ⟨t, ht', ex⟩ := (run_start σ rfl rfl).seq ht
  have e : Exec (start ;; p) (init (raw z x y a b)).st τ t := ex
  have halt : HaltsWithin (compile (start ;; p)) (init (raw z x y a b)) t :=
    e.haltsWithin_compile
  refine ⟨halt.mono ?_, ?_⟩
  · rw [timer, List.length_replicate]
    refine (ht'.trans (hc z)).trans ?_
    exact Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _))
  · rw [accepts_iff_acceptsWithin (time_le_iff.mpr halt), AcceptsWithin, and_iff_right halt,
      e.outputAt_compile]
    refine ho.trans ?_
    change J (x.take _,y.take _,a.take _,b.take _,z) = true ↔ _
    rw [clip z x y a b _ (length_lt_dsize (timer k z)).le]

end FiniteModules.Poly
