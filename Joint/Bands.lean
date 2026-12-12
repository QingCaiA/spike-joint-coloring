import Joint.Charge
import Last.Stagger

namespace Spike

/-- The strict inequality includes the integer rounding boundary. -/
theorem strict_folds {m a q b k : Nat} (hm : 6 ≤ m) (ha : m < a) (hq : 1 ≤ q)
    (hw : q+3 ≤ 2*m+1) (he : a+m+1+2 = q*(2*m+3)+(2*m+1))
    (hb : 0 < b) (hc : SquareMulti m a b k) :
    (5*(a+m+1)+3-(2*m+1))*b < k*(5*q) := by
  have h := Gap.square_lower hm ha hq hw he hc
  apply Nat.lt_of_not_ge
  intro bad
  have z := Nat.mul_le_mul_left ((7*q+1)*2) bad
  rw [Nat.add_mul,Nat.one_mul,← Nat.mul_assoc (7*q+1),Nat.mul_assoc ((7*q+1)*2),
      Nat.mul_left_comm k,show 10*q=2*(5*q) by omega,
      Nat.mul_left_comm k 2, ← Nat.mul_assoc (7*q+1) 2] at h
  omega

theorem strict_ordinary {m a q k : Nat} (hm : 6 ≤ m) (ha : m < a) (hq : 1 ≤ q)
    (hw : q+3 ≤ 2*m+1) (he : a+m+1+2 = q*(2*m+3)+(2*m+1))
    (hc : SquareCan m a k) :
    5*(a+m+1)+3 < k*(5*q)+(2*m+1) := by
  have h := strict_folds hm ha hq hw he (by decide : 0 < 1)
    ((fold_bridge (by omega) ha).mpr (one_iff.mp ((square_can_iff (by omega) ha).mp hc)))
  rw [Nat.mul_one] at h
  omega

private theorem need {m a q k d : Nat} (hm : 6 ≤ m) (ha : m < a) (hq : 1 ≤ q)
    (hw : q+3 ≤ 2*m+1) (he : a+m+1+2 = q*(2*m+3)+(2*m+1))
    (lo : d*(5*q)+7 ≤ 4*(2*m+1)) (hc : SquareCan m a k) : 2*m+3+d+1 ≤ k := by
  have h := strict_ordinary hm ha hq hw he hc
  by_cases l : k ≤ 2*m+3+d
  · have z := Nat.mul_le_mul_right (5*q) l
    rw [Nat.add_mul, Nat.mul_left_comm (2*m+3) 5 q,Nat.mul_comm (2*m+3) q] at z
    omega
  omega

/-- The cycle construction is optimal on each of these bands. -/
theorem cycle_band {m a q d : Nat} (hm : 6 ≤ m) (ha : m < a) (hq : 1 ≤ q)
    (hw : q+3 ≤ 2*m+1) (he : a+m+1+2 = q*(2*m+3)+(2*m+1))
    (lo : d*(5*q)+7 ≤ 4*(2*m+1)) (hi : 2*m+1 ≤ (d+1)*q+2) :
    SquareExact m a (2*m+3+d+1) := by
  refine ⟨(square_can_iff (by omega) ha).mpr ?_, fun _ => need hm ha hq hw he lo⟩
  have size : a+m+1 ≤ (2*m+3+d+1)*q := by
    rw [Nat.add_assoc (2*m+3),Nat.add_mul,Nat.mul_comm (2*m+3)]
    omega
  obtain ⟨c,h,_⟩ := cycle_upper (L := 2*m+1) (by omega) hq
    (by rw [show 2*m+1+2=2*m+3 by omega]; omega) size
  exact ⟨c,h⟩

/-- A uniform classification immediately below the unresolved end region. -/
theorem critical_band {m a q : Nat} (hm : 6 ≤ m) (ha : m < a)
    (he : a+m+1+2 = q*(2*m+3)+(2*m+1))
    (left : 2*m+1 ≤ 2*q+2) (right : 5*q+7 ≤ 4*(2*m+1)) :
    SquareExact m a (2*m+5) :=
  cycle_band (d := 1) hm ha (by omega) (by omega) he (by omega) (by omega)

/-- Expanded range for the inherited staggered construction. -/
theorem five_band {m a q : Nat} (hm : 6 ≤ m) (ha : m < a) (hq : 2 ≤ q)
    (he : a+m+1+2 = q*(2*m+3)+(2*m+1))
    (lo : 20*q+7 ≤ 4*(2*m+1)) (hi : 2*m+1+3 ≤ 6*q) :
    SquareExact m a (2*m+8) := by
  refine ⟨?_,fun k h => need (d := 4) hm ha (by omega) (by omega) he (by omega) h⟩
  rw [show 2*m+8=m+4+(m+4) by omega]
  have hmul := Int.mul_nonneg (show 0 ≤ (q : Int) by omega) (show 0 ≤ (m : Int) by omega)
  apply Rectangle.stagger (by omega) ha hq he 1 ((m : Int)-1-2*q)
  all_goals try simp only [Int.natCast_add,Int.cast_ofNat_Int,Int.mul_one]
  all_goals grind

/-- Another band where the staggered construction is optimal. -/
theorem seven_band {m a q : Nat} (hm : 6 ≤ m) (ha : m < a) (hq : 6 ≤ q)
    (he : a+m+1+2 = q*(2*m+3)+(2*m+1))
    (lo : 30*q+7 ≤ 4*(2*m+1)) (hi : 2*m+1 ≤ 8*q+1) :
    SquareExact m a (2*m+10) := by
  refine ⟨?_,fun k h => need (d := 6) hm ha (by omega) (by omega) he (by omega) h⟩
  rw [show 2*m+10=m+5+(m+5) by omega]
  have hmul := Int.mul_nonneg (show 0 ≤ (q : Int) by omega) (show 0 ≤ (m : Int) by omega)
  apply Rectangle.stagger (by omega) ha (by omega : 2 ≤ q) he 1 0
  all_goals try simp only [Int.natCast_add,Int.cast_ofNat_Int,Int.mul_one]
  all_goals grind

theorem seven_family (q : Nat) (hq : 6 ≤ q) :
    let m := 4*q
    let a := q*(2*m+3)+m-2
    m < a ∧ SquareExact m a (8*q+10) ∧ value (2*m+1) (a+m+1) = 8*q+11 := by
  let m := 4*q
  let a := q*(2*m+3)+m-2
  let n := a+m+1
  let K := 2*m+3
  have p := Nat.mul_le_mul_right K hq
  have ha : m < a := by unfold a K at *; omega
  have he : n+2 = q*K+(2*m+1) := by unfold K n a; omega
  have eq := seven_band (m := m) (a := a) (by unfold m; omega) ha (by omega : 6 ≤ q)
    he (by unfold m; omega) (by unfold m; omega)
  have div : n/K=q := by
    apply Nat.div_eq_of_lt_le
    · unfold K m at *; omega
    · rw [Nat.succ_mul]; unfold K at *; omega
  have rem : n%K=2*m-1 := by
    have := Nat.mod_add_div n K
    rw [div,Nat.mul_comm K] at this
    unfold m at *; omega
  have rat : ratio (2*m+1) n = (n,q) := by
    unfold ratio
    dsimp only
    rw [show 2*m+1+2=K by rfl,div,rem]
    unfold K m
    repeat' first | split | omega | rfl
  have hfloor : (n-1)/q = K+7 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul,Nat.mul_comm K]; unfold m at *; omega
    · rw [show K+7+1=K+8 by omega,Nat.add_mul,Nat.mul_comm K]; unfold m at *; omega
  change m < a ∧ SquareExact m a _ ∧ value (2*m+1) n = _
  refine ⟨ha,by rwa [show 8*q+10=2*m+10 by unfold m; omega],?_⟩
  unfold value
  rw [rat]
  dsimp only
  unfold K m at *
  omega

theorem near_6_139 : SquareExact 6 139 17 :=
  critical_band (q := 9) (by decide) (by decide) (by decide) (by decide) (by decide)

end Spike
