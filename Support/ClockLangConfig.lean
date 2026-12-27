import Support.ClockLangTime

/-! The three counter tracks. Operating mode is false, check mode true.
Only a control symbol in check mode can cancel a clock pair. -/
namespace ClockLang
open Relation
variable {C : Type}

structure Config (C : Type) where
  core : C
  left : ℕ
  right : ℕ
  saved : ℕ
  check : Bool

def start (x : C) : Config C := ⟨x,0,0,0,false⟩

variable (step : C → C → Prop) (stop : C) (T : ℕ)

inductive Edge : Config C → Config C → Prop
  | machine {x y i j} : step x y → Edge ⟨x,i,j,0,false⟩ ⟨y,i+1,j+1,0,false⟩
  | enter {x i j} : Edge ⟨x,i,j,0,false⟩ ⟨x,i,j,0,true⟩
  | cancel {x i j h} : Edge ⟨x,i+1,j+1,h,true⟩ ⟨x,i,j,h+1,true⟩

def Bad (c : Config C) : Prop :=
  c.check = true ∧ ((c.left = 0 ∧ 0 < c.right) ∨ (0 < c.left ∧ c.right = 0))

def valid (c : Config C) : Prop :=
  c.left = c.right ∧ (c.check = false → c.saved = 0) ∧
    timed step stop T (c.left + c.saved) c.core

theorem safe {c : Config C} (h : valid step stop T c) : ¬ Bad c := by
  rintro ⟨_,he⟩
  have := h.1
  omega

theorem edge (det : ∀ x y z, step x y → step x z → y = z)
    (done : ∀ y, ¬ step stop y) {a b : Config C} (e : Edge step a b) :
    valid step stop T a ↔ valid step stop T b := by
  cases e with
  | machine xy => simp only [valid,Nat.add_zero,Nat.succ.injEq,
      time_unique step stop det done xy T]
  | enter => simp [valid]
  | @cancel x i j h =>
    simp [valid,show i+1+h=i+(h+1) by omega]

theorem path (det : ∀ x y z, step x y → step x z → y = z)
    (done : ∀ y, ¬ step stop y) {a b : Config C} (e : EqvGen (Edge step) a b) :
    valid step stop T a ↔ valid step stop T b := by
  induction e with
  | rel _ _ h => exact edge step stop T det done h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem bounded (back : ∀ y, {x | step x y}.Finite) :
    {c | valid step stop T c}.Finite := by
  let atTime (p : C × ℕ) (w : Fin (T+1) × Bool) : Config C :=
    ⟨p.1,p.2-w.1.val,p.2-w.1.val,w.1.val,w.2⟩
  have hs := (ordinary_finite step stop back T).biUnion fun p _ =>
    Set.finite_range (atTime p)
  refine hs.subset ?_
  rintro ⟨x,i,j,h,b⟩ ⟨hi,_,ht⟩
  change i = j at hi
  change timed step stop T (i+h) x at ht
  have := time_le step stop ht
  have hp : (x,i+h) ∈ ordinary step stop T := ht
  refine Set.mem_biUnion hp ⟨(⟨h,by omega⟩,b),?_⟩
  simp [atTime,hi]

theorem predecessors (det : ∀ x y z, step x y → step x z → y = z)
    (back : ∀ y, {x | step x y}.Finite) (done : ∀ y, ¬ step stop y)
    {x : C} (run : ReflTransGen step x stop) :
    {c | EqvGen (Edge step) (start x) c}.Finite ∧
      ∀ c, EqvGen (Edge step) (start x) c → ¬ Bad c := by
  obtain ⟨k,hk⟩ := reaches step stop run
  have good (c) (hc : EqvGen (Edge step) (start x) c) : valid step stop k c :=
    (path step stop k det done hc).mp ⟨rfl,fun _ => rfl,initial step stop hk⟩
  exact ⟨(bounded step stop k back).subset (fun c hc => good c hc),
    fun c hc => safe step stop k (good c hc)⟩

end ClockLang
