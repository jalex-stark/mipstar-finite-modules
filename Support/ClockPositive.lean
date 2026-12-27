import Support.ClockAccept
import Mathlib.Data.Set.Finite.List

/-! Finiteness including arbitrary shuffles and reverse transitions. -/
namespace Stack
open Letter ClockLang
variable {X Q E : Type} (M : Machine X Q E) (stop : Core X Q) (T : ℕ)

def limit (p : Core X Q × ℕ) := p.1.x.length + p.1.y.length + 2*p.2 + 3

theorem fit (w : W X Q) (x y : List X) (i j k : ℕ) (h : acc M stop T w x y i j k) :
    ∃ p ∈ ordinary (step M) stop T,
      w.length + x.length + y.length + i + j + k ≤ limit p := by
  induction w generalizing x y i j k with
  | nil => exact (show False from h).elim
  | cons s w ih =>
    have push (x' y' : List X) (i' j' k' : ℕ) (e : acc M stop T w x' y' i' j' k')
        (eq : x.length+y.length+i+j+k+1 = x'.length+y'.length+i'+j'+k') :
        ∃ p ∈ ordinary (step M) stop T,
          (s::w).length + x.length + y.length + i + j + k ≤ limit p := by
      obtain ⟨p,hp,hb⟩ := ih x' y' i' j' k' e
      exact ⟨p,hp,by rw [List.length_cons]; omega⟩
    cases s with
    | l t => rw [acc] at h; exact push _ _ _ _ _ h (by simp; omega)
    | r t => rw [acc] at h; exact push _ _ _ _ _ h (by simp; omega)
    | a => rw [acc] at h; exact push _ _ _ _ _ h (by omega)
    | b | B | c | C =>
      rw [acc] at h
      exact push _ _ _ _ _ h.2 (by omega)
    | q t =>
      rw [acc] at h
      obtain ⟨rfl,hj,hk,ok⟩ := h
      exact ⟨(⟨x,y,t⟩,i),ok,by simp [limit]; omega⟩
    | h t =>
      rw [acc] at h
      obtain ⟨rfl,hj,hk,ok⟩ := h
      exact ⟨(⟨x,y,t⟩,i+(k-1)),ok,by simp [limit]; omega⟩

variable [Fintype X] [Fintype Q] [Finite E]
theorem finite : (language M stop T).Finite := by
  refine ((ordinary_finite (step M) stop (back M) T).biUnion
    fun p _ => List.finite_length_le (Letter X Q) (limit p)).subset ?_
  intro w hw
  obtain ⟨p,hp,h⟩ := fit M stop T w [] [] 0 0 0 hw
  exact Set.mem_biUnion hp (by simpa using h)

theorem detection (det : Det M) (u : Core X Q) (h : Halt M u) :
    Sec5.Linearize.ModuleDetected (rel M) (input u) := by
  obtain ⟨t,h,done⟩ := h
  obtain ⟨k,hk⟩ := reaches (step M) t h
  exact ClockLang.detect (rel M) (language M t k) (finite M t k)
    (closed M t k det done) (input u) (initial_word M t k hk)

end Stack
