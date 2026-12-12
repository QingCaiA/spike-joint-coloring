import Joint.Double

namespace Spike

/- The arc argument in Spike/Arc.lean (arc_bins), retaining the
   prescribed period of the explicit witness. -/
private theorem periodic_bins {L n k P q : Nat} (s : Int) (hq : 0 < q) (hp : 0 < P)
    (hk : P ≤ k*q)
    (hstep : ∀ d : Nat, Ban L n d → ∃ e z : Int,
      d*s = e + P*z ∧ (q : Int) ≤ e ∧ e+q ≤ P) :
    ∃ c, Proper L n k c ∧ Period P c := by
  have hp' : (0 : Int) < P := by omega
  refine ⟨fun x => (x*s % P).toNat / q, ⟨?_, ?_⟩, ?_⟩
  · intro x
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    have := Int.emod_lt_of_pos (x*s) hp'
    omega
  case refine_3 =>
    intro x
    dsimp only
    rw [Int.add_mul, Int.add_mul_emod_self_left]
  intro x d hd
  obtain ⟨e, z, he, hlo, hhi⟩ := hstep d hd
  dsimp only
  rw [Int.add_mul, he, ← Int.add_assoc, Int.add_mul_emod_self_left,
      ← Int.emod_add_emod (x*s) P e]
  let r := x*s % P
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < P := Int.emod_lt_of_pos _ hp'
  have hgap : r.toNat + q ≤ ((r+e) % P).toNat ∨
      ((r+e) % P).toNat + q ≤ r.toNat := by
    by_cases h : r + e < P
    · rw [Int.emod_eq_of_lt (by omega) h]
      omega
    · rw [← Int.sub_emod_right (r+e) P,
          Int.emod_eq_of_lt (by omega : 0 ≤ r+e-P) (by omega)]
      omega
  intro eq
  change r.toNat / q = ((r+e) % P).toNat / q at eq
  have h := Nat.mod_add_div r.toNat q
  rw [eq] at h
  have := Nat.mod_add_div ((r+e) % P).toNat q
  have := Nat.mod_lt r.toNat hq
  have := Nat.mod_lt ((r+e) % P).toNat hq
  omega

private theorem double_steps {L n q : Nat} (hl : 5 ≤ L) (hq : 0 < q)
    (hlo : q*(L+2) ≤ n+1) (d : Nat) (hd : Ban L n d) :
    ∃ e z : Int, (d : Int)*(2*q-1 : Nat) = e + (2*n-L : Nat)*z ∧
      ((2*q-1 : Nat) : Int) ≤ e ∧ e+(2*q-1 : Nat) ≤ (2*n-L : Nat) := by
  let A : Int := ↑(2*n-L : Nat)
  let t : Int := ↑(2*q-1 : Nat)
  have hm := Nat.mul_le_mul_right (L+2) (show 1 ≤ q by omega)
  rw [Nat.one_mul] at hm
  have ha : A = 2*(n : Int)-L := by unfold A; omega
  have ht : t = 2*(q : Int)-1 := by unfold t; omega
  have hlo' : (q : Int)*(L+2 : Int) ≤ n+1 := by
    have h : (↑(q*(L+2) : Nat) : Int) ≤ n+1 := by omega
    rw [Int.natCast_mul, Int.natCast_add] at h
    exact h
  have ht' : 1 ≤ t := by omega
  have hgap : t*((L : Int)+2) ≤ A := by
    rw [ht, Int.sub_mul, Int.mul_assoc, Int.one_mul]
    omega
  have hlim := Int.mul_le_mul_of_nonneg_left (show (2 : Int) ≤ (L : Int)+2 by omega)
    (show 0 ≤ t by omega)
  change ∃ e z : Int, (d : Int)*t = e + A*z ∧ t ≤ e ∧ e+t ≤ A
  rcases hd with h|h|h
  · have h₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (d : Int) by omega)
      (show 0 ≤ t by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_left (show (d : Int)+1 ≤ L+2 by omega)
      (show 0 ≤ t by omega)
    rw [Int.mul_one] at h₁
    rw [Int.mul_add t _ 1, Int.mul_one] at h₂
    refine ⟨t*d,0,?_,h₁,by omega⟩
    rw [Int.mul_zero, Int.add_zero, Int.mul_comm]
  · have h₁ := Int.mul_le_mul_of_nonneg_left (show (n : Int)-L ≤ d by omega)
      (show 0 ≤ t by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_left (show (d : Int)+1 ≤ n by omega)
      (show 0 ≤ t by omega)
    rw [Int.mul_add t _ 1, Int.mul_one] at h₂
    have h₃ : t*((n : Int)-L) - A*(q-1 : Int) = (n : Int)-q*L := by
      rw [ha,ht]; grind
    have h₄ : A*q - t*n = (n : Int)-q*L := by rw [ha,ht]; grind
    rw [Int.mul_add] at hlo'
    rw [Int.mul_sub A, Int.mul_one] at h₃
    refine ⟨t*d-A*(q-1 : Int),q-1,?_,?_,?_⟩
    · rw [Int.sub_add_cancel, Int.mul_comm]
    · rw [Int.mul_sub A, Int.mul_one]; omega
    · rw [Int.mul_sub A, Int.mul_one]; omega
  · have h' : (d : Int) = A-1 := by omega
    refine ⟨A-t,t-1,?_,by omega,by omega⟩
    rw [h', Int.sub_mul, Int.mul_sub A, Int.one_mul, Int.mul_one]
    omega

/-- Exact feasibility under prescribed period 2n-L throughout the
    interval q(L+2)-1 ≤ n ≤ q(L+2)+L-2. Every palette size is allowed. -/
theorem double_interval_iff {L n q k : Nat} (hl : 5 ≤ L) (ho : L%2 = 1)
    (hq : 0 < q) (hlo : q*(L+2) ≤ n+1) (hhi : n+2 ≤ q*(L+2)+L) :
    (∃ c, Proper L n k c ∧ Period (2*n-L) c) ↔ 2*n-L ≤ k*(2*q-1) := by
  have hm := Nat.mul_le_mul_right (L+2) (show 1 ≤ q by omega)
  rw [Nat.one_mul] at hm
  constructor
  · rintro ⟨c,hc,hp⟩
    exact double_period_bound (T := 2*q) hl ho (by omega) (by omega)
      (by omega) (by rw [Nat.mul_assoc]; omega) hc hp
  · intro h
    exact periodic_bins _ (by omega) (by omega) h (double_steps hl hq hlo)

/-- The exceptional branch is the last point of this interval. -/
theorem double_exceptional_iff {L n q k : Nat} (hl : 5 ≤ L) (ho : L%2 = 1)
    (hq : 0 < q) (hn : n+2 = q*(L+2)+L) :
    (∃ c, Proper L n k c ∧ Period (2*n-L) c) ↔ 2*n-L ≤ k*(2*q-1) :=
  double_interval_iff hl ho hq (by omega) (by omega)

/-- Ordinary coloring with a prescribed period, quantified over all
    palettes in the lower bound, including even ones. -/
def DoublePeriodExact (L n k : Nat) : Prop :=
  (∃ c, Proper L n k c ∧ Period (2*n-L) c) ∧
  ∀ j c, Proper L n j c → Period (2*n-L) c → k ≤ j

/-- The full band L/2 ≤ q < L has optimum L+4 under period 2n-L. -/
theorem double_band {L n q : Nat} (hl : 5 ≤ L) (ho : L%2 = 1)
    (hlo : L ≤ 2*q) (hhi : q < L) (hn : n+2 = q*(L+2)+L) :
    DoublePeriodExact L n (L+4) := by
  have hm := Nat.mul_le_mul_right (L+2) (show 1 ≤ q by omega)
  rw [Nat.one_mul] at hm
  have he : 2*n-L = 2*q*(L+2)+(L-4) := by rw [Nat.mul_assoc]; omega
  refine ⟨(double_exceptional_iff hl ho (by omega) hn).mpr ?_,?_⟩
  · rw [Nat.mul_comm (L+4), Nat.sub_mul, Nat.one_mul,
      show L+4 = L+2+2 by omega, Nat.mul_add (2*q) (L+2)]
    omega
  · intro j c hc hp
    have hb := double_period_bound (T := 2*q) hl ho (by omega) (by omega)
      (by omega) (by omega) hc hp
    apply Nat.le_of_not_gt
    intro hbad
    have hs := Nat.mul_le_mul_right (2*q-1) (show j ≤ L+3 by omega)
    rw [Nat.mul_comm (L+3), Nat.sub_mul, Nat.one_mul,
      show L+3 = L+2+1 by omega, Nat.mul_add (2*q) (L+2), Nat.mul_one] at hs
    omega

/-- In particular this holds at n = L²-8, including (m,a) = (6,154). -/
theorem double_endpoint {L n : Nat} (hl : 7 ≤ L) (ho : L%2 = 1)
    (hn : n+8 = L*L) : DoublePeriodExact L n (L+4) := by
  apply double_band (q := L-3) (by omega) ho (by omega) (by omega)
  have := Nat.mul_le_mul_right L hl
  rw [Nat.sub_mul, Nat.mul_add]
  omega

end Spike
