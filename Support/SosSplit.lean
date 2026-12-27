import Support.SosAngle

/-! Split an axis pair into its central fixed and orthogonal parts.
Only one compression identity is needed. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate
variable {G : Type} [Group G] {p q c : GA G} {r : ℝ}

lemma cut_mul (hc : Proj c) (cp : c*p=p*c) (q : GA G) :
    (c*p)*(c*q) = c*(p*q) := by
  rw [← mul_assoc,mul_assoc c p c,← cp,← mul_assoc,hc.idem,mul_assoc]

lemma cut_left (hc : Proj c) (p : GA G) : c*(1-c*p) = c*(1-p) := by
  rw [mul_sub,← mul_assoc,hc.idem,mul_sub]

lemma cut_right (hc : Proj c) (cp : c*p=p*c) : (1-c*p)*c = c*(1-p) := by
  rw [sub_mul,one_mul,mul_assoc,← cp,← mul_assoc,hc.idem,mul_sub,mul_one]

lemma cut_both (hc : Proj c) (cp : c*p=p*c) :
    c*(1-c*p)*c = c*(1-p) := by rw [mul_assoc,cut_right hc cp,← mul_assoc,hc.idem]

lemma cut_pair (hc : Proj c) (cp : c*p=p*c) (cq : c*q=q*c) :
    c*((1-c*p)*(1-c*q))*c = c*((1-p)*(1-q)) := by
  rw [← mul_assoc c,cut_left hc,mul_assoc,cut_right hc cq]
  exact cut_mul hc (by rw [mul_sub,sub_mul,one_mul,mul_one,cp]) _

lemma cut_fee (hc : Proj c) (cp : c*p=p*c) (cq : c*q=q*c)
    (h : Pos (fee r (1-c*p) (1-c*q))) : Pos (c * fee r (1-p) (1-q)) := by
  have a := h.conj c
  rw [hc.symm,fee,mul_add,mul_add,add_mul,add_mul,cut_pair hc cp cq,cut_pair hc cq cp,
    mul_smul_comm,smul_mul_assoc,mul_add,add_mul,cut_both hc cp,cut_both hc cq] at a
  rw [fee,mul_add,mul_add,mul_smul_comm,mul_add]
  exact a

lemma split_fee (hp : Proj p) (hq : Proj q) (pr : 0 < r) (lr : r ≤ 1)
    (hc : Proj c) (cp : c*p=p*c) (cq : c*q=q*c)
    (fix : c*(p*q) = c*(q*p)) (h : (1-c)*(q*p*q) = (r*r) • ((1-c)*q)) :
    Pos (fee r (1-p) (1-q)) := by
  have a := cut_fee hc cp cq (comm_fee (hc.join hp cp) (hc.join hq cq) pr.le
    (by rw [cut_mul hc cp,cut_mul hc cq,fix]))
  have bp : (1-c)*p = p*(1-c) := by rw [mul_sub,sub_mul,one_mul,mul_one,cp]
  have bq : (1-c)*q = q*(1-c) := by rw [mul_sub,sub_mul,one_mul,mul_one,cq]
  have b := cut_fee hc.opp bp bq (angle_fee (hc.opp.join hp bp) (hc.opp.join hq bq) pr lr
    (by rw [mul_assoc,cut_mul hc.opp bp,cut_mul hc.opp bq,← mul_assoc q,h]))
  have s := a.add b
  rwa [← add_mul,add_sub_cancel,one_mul] at s

end RootSOS
