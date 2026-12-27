import FiniteModules.Average

/-! The two averages need only satisfy the pair tables in a quotient.
Separate the commuting central summand and use the cubic on the rest. -/
noncomputable section
namespace FiniteModules.Heis

variable {G : Type} [Group G] {p q z : GA G} {c : ℝ}

def energy (c : ℝ) (x : GA G) := x*x - (1-c) • x

private lemma cut_mul (hz : Proj z) (hp : z*p = p*z) :
    z*p * (z*q) = z*(p*q) := by
  rw [← mul_assoc, mul_assoc z p z,← hp,← mul_assoc,hz.idem,mul_assoc]

private lemma commuting (hc : 0 ≤ c) (hp : Proj p) (hq : Proj q) (hz : Proj z)
    (zp : z*p = p*z) (zq : z*q = q*z) (he : z*(p*q) = z*(q*p)) :
    Squares (z * energy c (p+q)) := by
  have a := hz.mul hp zp
  have b := hz.mul hq zq
  have e : z*p * (z*q) = z*q * (z*p) := by
    rw [cut_mul hz zp,cut_mul hz zq,he]
  have h := (a.mul b e).squares
  have M := ((a.squares.smul hc).add (b.squares.smul hc)).add (h.add h)
  rw [cut_mul hz zp] at M
  rw [energy,mul_add,add_mul,add_mul,hp.idem,hq.idem,mul_sub,mul_smul_comm,
    mul_add,mul_add,mul_add,he] -- expand the cross terms
  rw [he] at M
  convert M using 1
  rw [mul_add]
  module

private lemma kill (hp : Proj p) (hq : Proj q) (hz : Proj z)
    (pq : p*q*p = z*(p*q) + (c*c) • ((1-z)*p))
    (qp : q*p*q = z*(q*p) + (c*c) • ((1-z)*q)) :
    let t := p+q-1
    (1-z)*(t+1)*(t*t - (c*c) • 1) = 0 := by
  let t := p+q-1
  have e₁ : p*t = p*q := by unfold t; rw [mul_sub,mul_add,hp.idem,mul_one,add_comm,add_sub_cancel_right]
  have e₂ : q*t = q*p := by unfold t; rw [mul_sub,mul_add,hq.idem,mul_one,add_sub_cancel_right]
  have f₁ : p*(t*t) = p*q*p := by
    rw [← mul_assoc,e₁]
    unfold t
    rw [mul_sub,mul_add,mul_assoc p q q,hq.idem,mul_one,add_sub_cancel_right]
  have f₂ : q*(t*t) = q*p*q := by
    rw [← mul_assoc,e₂]
    unfold t
    rw [mul_sub,mul_add,mul_assoc q p p,hp.idem,mul_one,add_comm,add_sub_cancel_right]
  have h₀ : (1-z)*z = 0 := by rw [sub_mul,one_mul,hz.idem,sub_self]
  have key (u v : GA G) :
      (1-z)* (z*(u*v) + (c*c) • ((1-z)*u)) = (c*c) • ((1-z)*u) := by
    rw [mul_add,← mul_assoc,h₀,zero_mul,zero_add,mul_smul_comm,← mul_assoc,hz.compl.idem]
  change (1-z)*(t+1)*(t*t - (c*c) • 1) = _
  rw [show t+1 = p+q from sub_add_cancel _ _,mul_sub,mul_assoc (1-z) (p+q),
    add_mul,f₁,f₂,pq,qp,mul_add,key,key,mul_smul_comm,mul_one,mul_add,smul_add,sub_self]

theorem pair_bound (hc : 0 < c) (hc' : c < 1) (hp : Proj p) (hq : Proj q) (hz : Proj z)
    (zp : z*p = p*z) (zq : z*q = q*z) (he : z*(p*q) = z*(q*p))
    (pq : p*q*p = z*(p*q) + (c*c) • ((1-z)*p))
    (qp : q*p*q = z*(q*p) + (c*c) • ((1-z)*q)) :
    Squares (energy c ((1-p)+(1-q))) := by
  have hp' : z*(1-p) = (1-p)*z := by rw [mul_sub,sub_mul,mul_one,one_mul,zp]
  have hq' : z*(1-q) = (1-q)*z := by rw [mul_sub,sub_mul,mul_one,one_mul,zq]
  have he' : z*((1-p)*(1-q)) = z*((1-q)*(1-p)) := by
    simp only [mul_sub,sub_mul,mul_one,one_mul,← mul_assoc z]
    rw [← mul_assoc] at he
    rw [he,mul_assoc]
    abel
  have h₁ := commuting hc.le hp.compl hq.compl hz hp' hq' he'
  have hs : dag (p+q-1) = p+q-1 := by rw [map_sub,map_add,hp.symm,hq.symm,dag_one]
  have ha : (1-z)*(p+q-1) = (p+q-1)*(1-z) := by
    simp only [sub_mul,one_mul,mul_sub,mul_one,mul_add,add_mul,zp,zq]
    abel
  have h₂ := Cubic.positive hc hc' hz.compl hs ha (kill hp hq hz pq qp)
  rw [show 1-(p+q-1) = (1-p)+(1-q) by abel] at h₂
  change Squares ((1-z)*energy c ((1-p)+(1-q))) at h₂
  have h := h₁.add h₂
  rw [← add_mul,show z + (1-z) = 1 by abel,one_mul] at h
  exact h

variable {F : Type} [Field F] [Fintype F] {U V Z : F → G}

theorem Pair.bound (h : Pair U V Z) (hu : Additive U) (hv : Additive V)
    (two : ∀ a : F, a+a = 0) (hc : 0 < c) (hc' : c < 1)
    (eq : (Fintype.card F : ℝ)⁻¹ = c*c) :
    Squares (energy c ((1-avg U)+(1-avg V))) := by
  apply pair_bound hc hc' hu.proj hv.proj h.add.proj (avg_comm h.left)
    (avg_comm h.right) h.central
  · rw [h.triple hu hv,eq]
  · rw [(h.reverse two).triple hv hu,eq]

end FiniteModules.Heis
