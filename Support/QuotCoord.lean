import Support.QuotBits
import Support.TailOrbit

/-! Binary coordinates and the extension of compatible root tuples. -/
noncomputable section
open Filter Finset Sec5.Selected SteinbergAction Sec4.Characters
namespace Improve.Bit
variable {ι G E : Type} {m : ℕ} {f : Filter ι} {q : ι → Sample G}

lemma ext_sum {U : Type} [AddCommGroup U] (a : Fin m → U) (v : V m) :
    ext a v = ∑ i, if v i ≠ 0 then a i else 0 := by
  rw [ext, sum_map_toList, sum_filter]

lemma ext_zero {U : Type} [AddCommGroup U] (a : Fin m → U) : ext a 0 = 0 := by
  simp [ext_sum]

lemma ext_add (a : Fin m → Space f q) (v w : V m) : ext a (v+w) = ext a v + ext a w := by
  rw [ext_sum,ext_sum,ext_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have z (t : ZMod 2) : t = 0 ∨ t = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
  rcases z (v i) with hv | hv <;> rcases z (w i) with hw | hw <;>
    simp [hv,hw,show (1 : ZMod 2) + 1 = 0 by decide,twice]

lemma coords (v : V m) : ext (fun i => coord i) v = v := by
  rw [ext_sum]
  funext k
  rw [sum_apply]
  simp only [ite_apply, Pi.zero_apply,coord]
  rw [sum_eq_single k]
  · simp only [if_true]
    exact (by decide : ∀ x : ZMod 2, (if x ≠ 0 then 1 else 0) = x) _
  · intro i _ hi
    simp [hi]
  · simp

lemma ext_eq (a : V m → Space f q) (hz : a 0 = 0)
    (ha : ∀ v w, a (v+w) = a v + a w) (v : V m) :
    a v = ext (fun i => a (coord i)) v := by
  let b : V m →+ Space f q := ⟨⟨a,hz⟩,ha⟩
  have eq := congrArg b (coords v).symm
  rw [ext_sum,map_sum] at eq
  change b v = ext (fun i => b (coord i)) v
  rw [ext_sum]
  simpa only [apply_ite b,map_zero] using eq

variable [Ring E] (T : Roots m E (Space f q))

theorem fix_kernel (a : T.W) {l k : Fin m} (hlk : l ≠ k) (s : E) (v : V m)
    (hv : v k = 0) : T.x l k s (ext a.val v) = ext a.val v := by
  rw [ext_sum,map_sum]
  apply sum_congr rfl
  intro i _
  split
  · next hi => exact (T.compatible a).fixed hlk (by rintro rfl; contradiction) s
  · exact map_zero _

theorem unit_move (a : T.W) {l k : Fin m} (hlk : l ≠ k) (v : V m) :
    T.x l k 1 (ext a.val v) = ext a.val (RankTail.transv l k v) := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v k) with hv | hv
  · rw [fix_kernel T a hlk _ v hv]
    simp [RankTail.transv,hv]
    exact (congrArg (ext a.val) (add_zero v)).symm
  · have zero : (v + coord k) k = 0 := by
      simp [coord,hv,show (1 : ZMod 2) + 1 = 0 by decide]
    have fix := fix_kernel T a hlk 1 _ zero
    rw [ext_add,ext_coord,map_add,(T.compatible a).unit hlk] at fix
    have mv : RankTail.transv l k v = v + coord l := by rw [RankTail.transv,hv]; rfl
    rw [mv,ext_add,ext_coord]
    apply add_left_cancel (a := a.val k + a.val l)
    rw [add_comm _ (T.x l k 1 _),fix,add_add_add_comm,twice,add_zero,add_comm]

end Improve.Bit
