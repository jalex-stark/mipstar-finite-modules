import Support.SosCone

/-! The two-projection inequality as an identity of sums of squares.
On the noncentral part the compression PQP equals r²P. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate
variable {G : Type} [Group G] {p q c : GA G} {r : ℝ}

lemma half_angle (hp : Proj p) (hq : Proj q) (h : q*p*q = (r*r) • q) :
    Pos ((r*r) • (p+q) - r • (p*q+q*p)) := by
  have e : adj (r • p - p*q) * (r • p - p*q) =
      (r*r) • (p+q) - r • (p*q+q*p) := by
    rw [adj_sub,adj_smul,adj_mul,hp.symm,hq.symm,sub_mul,mul_sub,mul_sub,
      smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,
      ← mul_assoc p p q,mul_assoc q p p,← mul_assoc (q*p) p q,
      mul_assoc q p p,hp.idem,h,smul_add,smul_add]
    abel
  rw [← e]
  exact square _

lemma angle (hp : Proj p) (hq : Proj q) (pr : 0 < r) (h : q*p*q = (r*r) • q) :
    Pos ((1+r) • (1:GA G) - (p+q)) := by
  have pos : Pos (r • (p+q) - (p*q+q*p)) := by
    apply Pos.unsmul pr
    rw [smul_sub,smul_smul]
    exact half_angle hp hq h
  let a := (1+r) • (1:GA G) - (p+q)
  have self : adj a = a := by simp only [a,adj_sub,adj_add,adj_smul,adj_one,hp.symm,hq.symm]
  have e : (1+r) • a = adj a * a + (r • (p+q) - (p*q+q*p)) := by
    rw [self]
    unfold a
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,add_mul,
      mul_add,hp.idem,hq.idem,smul_add,smul_sub]
    module
  exact Pos.unsmul (show 0 < 1+r by linarith) (e.symm ▸ (square a).add pos)

def fee (r : ℝ) (p q : GA G) := p*q + q*p + r • (p+q)

lemma angle_fee (hp : Proj p) (hq : Proj q) (pr : 0 < r) (lr : r ≤ 1)
    (h : q*p*q = (r*r) • q) : Pos (fee r (1-p) (1-q)) := by
  let a := (1+r) • (1:GA G) - (p+q)
  have self : adj a = a := by simp only [a,adj_sub,adj_add,adj_smul,adj_one,hp.symm,hq.symm]
  have e : fee r (1-p) (1-q) = adj a * a + (1-r) • a := by
    rw [self]
    unfold a fee
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,add_mul,
      mul_add,hp.idem,hq.idem,smul_add,smul_sub]
    module
  rw [e]
  exact (square a).add ((angle hp hq pr h).smul (sub_nonneg.mpr lr))

lemma comm_fee (hp : Proj p) (hq : Proj q) (pr : 0 ≤ r) (h : p*q=q*p) :
    Pos (fee r (1-p) (1-q)) := by
  have eq : (1-p)*(1-q) = (1-q)*(1-p) := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,h]; abel
  exact ((hp.opp.join hq.opp eq).pos.add (hq.opp.join hp.opp eq.symm).pos).add
    ((hp.opp.pos.add hq.opp.pos).smul pr)

end RootSOS
