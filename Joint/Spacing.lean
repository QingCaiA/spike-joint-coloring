import Joint.Orbit

namespace Spike.Orbit

theorem halve {L a : Int} (ho : L%2=1) (h : L ∣ 2*a) : L ∣ a := by
  obtain ⟨t,ht⟩ := h
  have e : t%2=0 := by
    have := congrArg (fun u : Int => u%2) ht
    rw [Int.mul_emod L, ho, Int.one_mul] at this
    omega
  exact ⟨t/2,by
    have h' : 2*(t/2)=t := by omega
    grind⟩

variable {L B M : Int} {c : Int → Nat} {J : Int → Int}

namespace Lift
variable (H : Lift L B M c J)
include H

theorem pos : 0 < B ∧ 0 < M := by
  have hl := H.size
  have hw := H.width
  have := H.range
  have := Int.mul_le_mul_of_nonneg_right hl (show 0 ≤ L by omega)
  omega

private theorem average {h k a : Int} (le : ∀ i, J (i+h)-J i+k ≤ a) :
    h*(M-L)+k*B ≤ a*B := by
  have walk (u : Nat) : J (0+u*h)-J 0 ≤ (a-k)*u := by
    induction u with
    | zero => simp
    | succ u ih =>
      have := le (0+u*h)
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul,← Int.add_assoc,Int.mul_add,Int.mul_one]
      omega
  have := H.pos
  have w := walk B.toNat
  rw [Int.toNat_of_nonneg (by omega),Int.mul_comm B h,repeat_shift H.cycle, Int.sub_mul] at w
  omega

private theorem cycleC (u j : Int) : c ((u+j*M)*B) = c (u*B) := by
  have e := H.carry B u
  rw [show B*L+(u+J B)*B=(0:Int)*L+(u+M+J 0)*B by
      have a := H.cycle 0
      rw [Int.zero_add] at a
      grind,H.carry] at e
  have g (v : Int) : c ((v+M)*B) = c (v*B) := by
    have a := H.cycle 0
    rw [Int.zero_add] at a
    have b := H.carry B v
    rw [show B*L+(v+J B)*B=(0:Int)*L+(v+M+J 0)*B by grind,H.carry] at b
    exact b
  apply both (P := fun z => c ((u+z*M)*B) = c (u*B)) (by simp) _ j
  intro i
  rw [Int.add_mul i 1 M,Int.one_mul,← Int.add_assoc,g]

private theorem zero_case {u v r i : Int}
    (hu : 0 ≤ u) (hu' : u < M) (hv : 0 ≤ v) (hv' : v < M)
    (he : c (u*B) = c (v*B)) (a : 0 ≤ i) (b : i ≤ L+3)
    (eq : (v-u)*L=r*M+i) (h : L ∣ r*B) : u = v ∧ i = 0 := by
  have hl := H.size
  have hw := H.width
  have ho := H.odd
  have h8 : L ∣ 2*(2*(2*r)) := by
    obtain ⟨z,hz⟩ := h
    exact ⟨r*(L-1)-z,by grind⟩
  obtain ⟨s,hs⟩ := halve ho (halve ho (halve ho h8))
  have e : i = (v-u-s*M)*L := by grind
  by_cases t : v-u-s*M = 0
  · rw [t,Int.zero_mul] at e
    have := H.pos
    by_cases g : 0 < s
    · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ s by omega) (show 0 ≤ M by omega)
      rw [Int.one_mul] at this
      omega
    by_cases g' : s < 0
    · have := Int.mul_le_mul_of_nonneg_right (show s ≤ -1 by omega) (show 0 ≤ M by omega)
      rw [Int.neg_mul,Int.one_mul] at this
      omega
    rw [show s=0 by omega,Int.zero_mul] at t
    omega
  have f : v-u-s*M=1 := by
    by_cases g : v-u-s*M < 0
    · have := Int.mul_neg_of_neg_of_pos g (show 0 < L by omega)
      omega
    by_cases g' : 2 ≤ v-u-s*M
    · have := Int.mul_le_mul_of_nonneg_right g' (show 0 ≤ L by omega)
      omega
    omega
  rw [show v=u+1+s*M by omega,H.cycleC] at he
  have := H.avoid _ _ he
  rw [Int.add_mul,Int.one_mul] at this
  omega

private theorem inequalities {u v r i h d : Int}
    (he : c (u*B) = c (v*B)) (a : 0 ≤ i)
    (eq : (v-u)*L=r*M+i) (dh : h*L=r*B+d) (hd : 1 ≤ d) (hd' : d < L) :
    d*(M-L)+(L-i)*B ≤ 0 ∧
    (d = 1 → d*(M-L)+(L-i)*B+L*(2*B+L-M) ≤ 0) := by
  let G := fun j => J (j+h)-J j+(r-(v-u))
  have hl := H.size
  have hr := H.range
  have hp := H.pos
  have gap (j : Int) : G j ≠ 0 ∧ G j ≠ 1 := by
    have t := H.avoid _ _ ((H.carry j v).trans (he.symm.trans (H.carry (j+h) u).symm))
    rw [show (j+h)*L+(u+J (j+h))*B-(j*L+(v+J j)*B)=d+G j*B by unfold G; grind] at t
    constructor <;> intro e <;> rw [e] at t <;> simp only [Int.zero_mul,Int.one_mul] at t <;> omega
  have sg (j : Int) : G 0 < 0 ↔ G j < 0 := by
    apply both (P := fun j => G 0 < 0 ↔ G j < 0) Iff.rfl _ j
    intro k
    have := H.inc k
    have e := H.inc (k+h)
    rw [show k+h+1=k+1+h by omega] at e
    have := gap k
    have := gap (k+1)
    unfold G at *
    omega
  have neg : G 0 < 0 := by
    by_cases l : G 0 < 0
    · exact l
    have ub := H.average (h := -h) (k := -(r-(v-u))) (a := -2) (by
      intro j
      have := sg (j+ -h)
      have := gap (j+ -h)
      unfold G at *
      rw [show j+ -h+h=j by omega] at *
      omega)
    have x := Int.mul_le_mul_of_nonneg_left ub (show 0 ≤ L by omega)
    have em : L*(-h*(M-L)+ -(r-(v-u))*B) = B*i-d*(M-L) := by grind
    rw [em] at x
    have y := Int.mul_lt_mul_of_pos_left (show M-L < 2*B by omega) (show 0 < d by omega)
    have z := Int.mul_lt_mul_of_pos_right hd' hp.1
    have w := Int.mul_nonneg (Int.le_of_lt hp.1) a
    rw [show d*(2*B)=2*(d*B) by grind] at y
    rw [show L*(-2*B)= -(2*(L*B)) by grind] at x
    omega
  constructor
  · have s := H.average (h := h) (k := r-(v-u)) (a := -1) (fun j => by have z := (sg j).mp neg; unfold G at z; omega)
    have x := Int.mul_le_mul_of_nonneg_left s (show 0 ≤ L by omega)
    rw [show L*(h*(M-L)+(r-(v-u))*B) = d*(M-L)-i*B by grind,
        show L*(-1*B)= -(L*B) by grind] at x
    rw [Int.sub_mul]
    omega
  · intro hd1
    have s := H.average (h := h-1) (k := r-(v-u)+2) (a := -1) (by
      intro j
      have e := H.avoid _ _ ((H.carry j v).trans (he.symm.trans (H.carry (j+(h-1)) u).symm))
      have g := (sg j).mp neg
      have inc := H.inc (j+(h-1))
      rw [show j+(h-1)+1=j+h by omega] at inc
      unfold G at g
      by_cases q : J (j+(h-1))-J j+(r-(v-u)+2) = 0
      · have := e (.inr (.inr (by grind)))
        contradiction
      omega)
    have x := Int.mul_le_mul_of_nonneg_left s (show 0 ≤ L by omega)
    rw [show L*((h-1)*(M-L)+(r-(v-u)+2)*B) =
        d*(M-L)-i*B+L*(2*B+L-M) by grind,
        show L*(-1*B)= -(L*B) by grind] at x
    rw [Int.sub_mul]
    omega

private theorem one_impossible {u v r h N : Int}
    (eq : (v-u)*L=r*M+(L+3)) (dh : h*L=r*B+1)
    (div : M=N*(L+3))
    (bad : 1*(M-L)+(L-(L+3))*B+L*(2*B+L-M) ≤ 0) : False := by
  have hl := H.size
  have hr := H.range
  have hw := H.width
  let w := 2*B+L-M
  have ew : w = 2*B+L-M := rfl
  have small : w < L := by
    by_cases b : L ≤ w
    · have x := Int.mul_le_mul_of_nonneg_left b (show 0 ≤ L-1 by omega)
      rw [Int.sub_mul,Int.sub_mul,Int.one_mul,Int.one_mul,ew] at x
      rw [Int.one_mul, show L-(L+3)= -3 by omega] at bad
      omega
    omega
  have a : w = (2*L-7-N)*(L+3)+5 := by grind
  have ww : w = 5 := by
    by_cases e : 2*L-7-N=0
    · rw [e,Int.zero_mul] at a
      omega
    by_cases b : 2*L-7-N < 0
    · have := Int.mul_le_mul_of_nonneg_right (show 2*L-7-N ≤ -1 by omega)
        (show 0 ≤ L+3 by omega)
      rw [Int.neg_mul,Int.one_mul] at this
      omega
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 2*L-7-N by omega)
      (show 0 ≤ L+3 by omega)
    rw [Int.one_mul] at this
    omega
  have dvd : L ∣ (3:Int) := by
    have x : 8*r-1=(r*(L-1)-h)*L := by grind
    have y' : 5*r-1=(2*h+r+1-(v-u))*L := by grind
    exact ⟨5*(r*(L-1)-h)-8*(2*h+r+1-(v-u)),by grind⟩
  have := Int.le_of_dvd (by decide : (0:Int)<3) dvd
  omega

/-- Distinct equal-colored points on the B-fibre have directed
    separation at least L+3 after multiplying the indices by L modulo M.
    At equality on a cycle divisible by L+3, the carry has residue -2. -/
theorem spacing {u v r i : Int}
    (hu : 0 ≤ u) (hu' : u < M) (hv : 0 ≤ v) (hv' : v < M)
    (he : c (u*B) = c (v*B)) (a : 0 ≤ i) (b : i ≤ L+3)
    (eq : (v-u)*L=r*M+i) :
    (u=v ∧ i=0) ∨ (i=L+3 ∧ ∀ N, M=N*(L+3) → L ∣ r*B+2) := by
  have hl := H.size
  have hr := H.range
  have hp := H.pos
  let d := (-(r*B))%L
  let h := -((-(r*B))/L)
  have dh : h*L=r*B+d := by
    have := Int.emod_add_mul_ediv (-(r*B)) L
    unfold h d
    rw [Int.neg_mul,Int.mul_comm _ L]
    omega
  have hd : 0 ≤ d := Int.emod_nonneg _ (by omega)
  have hd' : d < L := Int.emod_lt_of_pos _ (by omega)
  by_cases z : d=0
  · exact .inl (H.zero_case hu hu' hv hv' he a b eq ⟨h,by rw [Int.mul_comm L h]; omega⟩)
  obtain ⟨x,y'⟩ := H.inequalities he a eq dh (by omega) hd'
  have extra := Int.mul_pos (show 0 < L-1 by omega) (show 0 < 2*B+L-M by omega)
  rw [Int.sub_mul,Int.one_mul] at extra
  have lower := Int.mul_lt_mul_of_pos_left (show B < M-L by omega) (show 0 < d by omega)
  have e : L+d < i := by
    by_cases le : i ≤ L+d
    · have l := Int.mul_le_mul_of_nonneg_right (show -d ≤ L-i by omega)
        (show 0 ≤ B by omega)
      rw [Int.neg_mul] at l
      omega
    omega
  have one : d=1 → L+3 ≤ i := by
    intro e'
    have u' := y' e'
    rw [e',Int.one_mul] at u'
    by_cases t : i ≤ L+2
    · have l := Int.mul_le_mul_of_nonneg_right (show -2 ≤ L-i by omega)
        (show 0 ≤ B by omega)
      omega
    omega
  refine .inr ⟨by omega,?_⟩
  intro N hN
  by_cases c' : d=1
  · have hi : i=L+3 := by omega
    subst i
    exact False.elim (H.one_impossible eq (by omega : h*L=r*B+1) hN (by simpa [c'] using y' c'))
  exact ⟨h,by rw [Int.mul_comm L h]; omega⟩

end Lift
end Spike.Orbit
