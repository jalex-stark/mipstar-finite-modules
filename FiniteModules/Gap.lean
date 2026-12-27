import FiniteModules.Inputs
import FiniteModules.Direct
import FiniteModules.Internals

/-! The two-player game with an inverse polynomial gap, for every recursively
enumerable language. It is given by a list of forbidden plays, computed in
polynomial time from the input. -/
noncomputable section
namespace FiniteModules.Poly
open MIPStar Filter Sec7 Sec5.Linearize Parameters
open MIPStar.Machine hiding step
open Nat.Partrec (Code)

/-- `uniform_gap` for an arbitrary set of bad inputs. -/
theorem gap_of {G : Code → CGame} {b : Code → ℕ} (bad : Code → Prop)
    (h : ∀ p : ℕ → Code, (∀ i, bad (p i)) →
      ∀ (d e : ℕ → ℕ) (S : ∀ i, Strategy (G (p i)) (d i) (e i)),
      Sec7.Smooth.Rapid atTop (fun i => scale b i (p i)) (fun i => loss (C := G (p i)) (S i)) →
      False) :
    ∃ j : ℕ, ∀ c, bad c → (G c).qValue ≤ 1 - 1 / (denominator b j c : ℝ) := by
  by_contra! hn
  choose p hp hv using hn
  have hw (i) := (G (p i)).toGame.exists_qStrategy_fin_gt
    (c := 1 - 1 / (denominator b i (p i) : ℝ))
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by exact_mod_cast denominator_pos b i (p i)) |>.trans (by norm_num))) (hv i)
  choose d e S hS using hw
  refine h p hp d e S (rapid_diagonal b p _ ?_ ?_)
  · intro i
    exact sub_nonneg.mpr ((G (p i)).toGame.winProb_le_one (S i).corr_isProb)
  · intro i
    unfold loss
    linarith only [hS i]

variable {S O : Type} [Fintype S] [Finite O] (eqs : O → List S × Option (List S))

/-- `direct_groups` with the balanced words. -/
theorem quick_groups : letI := finEnc S;
    ∃ (m : ℕ) (D : Layout m S (AuxName m S)), Auxiliary D ∧
      Suffix.Adequate D.a eqs D.ambient ∧ Realize eqs D ∧
      ∀ v, PolyTime fun w : List S => (letI := finEnc (AuxName m S); toDat (D.spell w v)) := by
  letI := finEnc S
  obtain ⟨m,a,l,v,ok⟩ := TrueRows.finite eqs
  letI := finEnc (AuxName m S)
  let F := FieldOf (Fintype.card S) m
  let t := fun j => TrueRows.rows eqs m (v j)
  obtain ⟨h,r,hu,models⟩ := Heis.presentation (Axis m S) F
  let D : Layout m S (AuxName m S) := Balanced.layout a r t
  refine ⟨m,D,?_,ok,Balanced.realize eqs a r v models,fun i => ?_⟩
  · letI : Fintype F := Fintype.ofFinite _
    have large : 2*(Fintype.card (Axis m S) : ℝ) < Real.sqrt (Fintype.card F : ℝ) := by
      have card : Fintype.card F = Nat.card F := Nat.card_eq_fintype_card.symm
      rw [lengthH,card]
      exact field_large (Fintype.card S) m
    have hs := Heis.certificate hu Blocks.twice large
    unfold Auxiliary
    rw [← lengthH m S]
    change Identity (Prepared.presentation r) (Decompose.signed (AuxName m S)) _
    convert hs using 1
  · exact PolyTime.toDat_iff.mpr (spell_poly i)

theorem language_gap {L : List Bool → Prop} (hL : REPred L) :
    ∃ (V : List Bool → List Play) (K : List Bool → ℕ), PolyTime V ∧ PolyBound K ∧
      ∀ z, 0 < K z ∧ Grid.size (V z) ≤ K z ∧ (L z → Perfect (Grid.game (V z))) ∧
        (¬L z → (Grid.game (V z)).qValue ≤ 1 - 1 / (K z : ℝ)) := by
  obtain ⟨S,O,fS,fO,eqs,w,hw,clock⟩ := words hL
  letI := finEnc S
  obtain ⟨m,D,aux,ok,realize,hs⟩ := quick_groups eqs
  letI := finEnc (AuxName m S)
  have hs (v) : PolyTime fun w : List S => D.spell w v := PolyTime.toDat_iff.mp (hs v)
  letI : Denumerable (List Bool) := Denumerable.ofEncodableOfInfinite _
  let e : Code ≃ List Bool := (Denumerable.eqv Code).trans (Denumerable.eqv (List Bool)).symm
  let b := fun c => Checks.reserve D (w (e c))
  obtain ⟨j,hj⟩ := gap_of (G := fun c => Packet.verify (Checks.file D (w (e c)))) (b := b)
    (fun c => ¬L (e c)) (by
      intro p hp d f A hA
      obtain ⟨n,fn,dn,nn,T,r,hr,rapid,pass⟩ := extract_game D (fun c => w (e c)) p d f A hA
      let U := Ultrafilter.of (atTop : Filter ℕ)
      have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
      have det := transfer_direct Internal.alt aux ok U hu ((scale_top b p).mono_left hu)
        hr (fun j => (rapid j).mono_left hu) (w := fun i => w (e (p i)))
        (fun i => Checks.fits D _ (Nat.le_add_left _ _)) T pass
      obtain ⟨i,hi⟩ := det.exists
      exact hp i ((clock _).mpr hi))
  have hb : PolyBound fun z => Checks.reserve D (w z) := (reserve_bound D hs).comp hw.sizeBound
  let K := fun z => (j+2+Checks.reserve D (w z))^(j+1)
  refine ⟨fun z => Packet.bans (Checks.file D (w z)),K,bans_poly.comp ((file_poly D hs).comp hw),
    ((PolyBound.const (j+2)).add hb).pow (j+1),fun z => ⟨by positivity,?_,fun h => ?_,fun h => ?_⟩⟩
  · have h₁ := Checks.volume_le D (w z)
    unfold Packet.volume at h₁
    refine (show Grid.size (Packet.bans (Checks.file D (w z))) ≤
      j+2+Checks.reserve D (w z) by omega).trans (Nat.le_self_pow (by omega) _)
  · exact exact_game D (w z) (realize _ ((clock z).mp h))
  · have h := hj (e.symm z) (by simpa using h)
    simpa only [Equiv.apply_symm_apply,b,denominator,scale,K,Packet.verify] using h

end FiniteModules.Poly
