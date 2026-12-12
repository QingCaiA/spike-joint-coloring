import Joint.Local
import Joint.Witness
import Joint.Ideal
import Joint.Upper
import Joint.Bands
import Spike.Double

namespace Spike

/-- Prescribing 2a+1 as a period does not require it to be the least period. -/
def SquarePeriod (m a k : Nat) : Prop :=
  ∃ c : Int → Nat, (∀ x, c x < k) ∧ (∀ x y, SquareAdj m a x y → c x ≠ c y) ∧
    Period (2*a+1) c

theorem period_bridge {m a k : Nat} (hm : 2 ≤ m) (ha : m < a) :
    SquarePeriod m a k ↔
      ∃ c, Proper (2*m+1) (a+m+1) k c ∧ Period (2*(a+m+1)-(2*m+1)) c := by
  rw [show 2*(a+m+1)-(2*m+1)=2*a+1 by omega]
  constructor
  · rintro ⟨c,u,v,w⟩
    refine ⟨c,⟨u,?_⟩,w⟩
    intro x d hd
    exact v _ _ ((square_adj_iff hm ha _ _).mpr
      (by rwa [show (x-(x+(d:Int))).natAbs=d by omega]))
  rintro ⟨c,⟨u,v⟩,w⟩
  refine ⟨c,u,?_,w⟩
  intro x y h
  have hd := (square_adj_iff hm ha _ _).mp h
  by_cases he : x ≤ y
  · have e := v x _ hd
    rwa [show x+(x-y).natAbs=y by omega] at e
  have e := v y _ hd
  rw [show y+(x-y).natAbs=x by omega] at e
  exact e.symm

theorem square_double_iff {m a k q : Nat} (hm : 2 ≤ m) (ha : m < a) (hq : 0 < q)
    (lo : q*(2*m+3) ≤ a+m+1+1) (hi : a+m+1+2 ≤ q*(2*m+3)+(2*m+1)) :
    SquarePeriod m a k ↔ 2*a+1 ≤ k*(2*q-1) := by
  rw [period_bridge hm ha, double_interval_iff (by omega) (by omega) hq lo hi]
  rw [show 2*(a+m+1)-(2*m+1)=2*a+1 by omega]

/-- Where the two constraints diverge: a block must contain failures in
    both directions. The witnesses can be different. -/
def Defects (n A R : Nat) (c : Int → Nat) : Prop :=
  ∀ t : Int, (∃ x, t ≤ x ∧ x < t+R ∧ c x ≠ c (x+n) ∧ c x ≠ c (x+A)) ∧
    (∃ y, t ≤ y ∧ y < t+R ∧ c y ≠ c (y-n) ∧ c y ≠ c (y-A))

theorem endpoint_local {m a : Nat} (hm : 6 ≤ m) (ha : m < a)
    (he : a+m+1+8=(2*m+1)*(2*m+1))
    {c : Int → Nat} (hc : ∀ x, c x < 2*m+4)
    (hs : ∀ x y, SquareAdj m a x y → c x ≠ c y) :
    Defects (a+m+1) (2*a+1) (Orbit.radius (2*m+1) (a+m+1)) c := by
  have h : Proper (2*m+1) (a+m+1) (2*m+1+3) c := by
    refine ⟨hc,?_⟩
    intro x d hd
    apply hs
    apply (square_adj_iff (by omega) ha _ _).mpr
    rwa [show (x-(x+(d:Int))).natAbs=d by omega]
  intro t
  obtain ⟨x,u,v,e,f⟩ := Orbit.forward (by omega) (by omega) he h t
  obtain ⟨y,i,j,g,l⟩ := Orbit.backward (by omega) (by omega) he h t
  exact ⟨⟨x,u,v,e,by rwa [show x+((2*a+1:Nat):Int)=x+2*(↑(a+m+1:Nat):Int)-↑(2*m+1:Nat) by omega]⟩,
    ⟨y,i,j,g,by rwa [show y-((2*a+1:Nat):Int)=y-2*(↑(a+m+1:Nat):Int)+↑(2*m+1:Nat) by omega]⟩⟩

theorem local_6_154 {c : Int → Nat} (hc : ∀ x, c x < 16)
    (hs : ∀ x y, SquareAdj 6 154 x y → c x ≠ c y) :
    Defects 161 309 6880224 c :=
  endpoint_local (by decide) (by decide) (by decide) hc hs

theorem test_6_154 :
    SquareCan 6 154 17 ∧ (∀ k, SquareCan 6 154 k → 16 ≤ k) ∧
    SquarePeriod 6 154 17 ∧ (∀ k, SquarePeriod 6 154 k → 17 ≤ k) ∧
    SquareMulti 6 154 532 8504 ∧ 8504 < 16*532 := by
  have h (k : Nat) := square_double_iff (m := 6) (a := 154) (q := 10) (k := k)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have a := (h 17).mpr (by decide)
  obtain ⟨c,b,d,_⟩ := a
  refine ⟨⟨c,b,d⟩,?_,(h 17).mpr (by decide),?_,Rectangle.folded_counterexample.1,by decide⟩
  · intro k e
    have := strict_ordinary (q := 10) (by decide) (by decide) (by decide) (by decide)
      (by decide) e
    omega
  intro k e
  have := (h k).mp e
  omega

/-- An infinite family on the equality line where strictness is needed.
    The previous border lower bound does not rule out one fewer color. -/
theorem edge_family (s : Nat) (hs : 1 ≤ s) :
    let m := 5*s+1
    let q := 8*s+1
    let K := 2*m+3
    let a := q*K+m-2
    let n := a+m+1
    m < a ∧ n+2=q*K+(2*m+1) ∧ 5*n+3=5*q*(K+1)+(2*m+1) ∧
    4*n ≤ 4*q*(K+1)+(2*m+1) ∧ SquareExact m a (K+2) := by
  let m := 5*s+1
  let q := 8*s+1
  let K := 2*m+3
  let a := q*K+m-2
  have u := Nat.mul_le_mul_right K (show 1 ≤ q by unfold q; omega)
  rw [Nat.one_mul] at u
  have ha : m < a := by unfold a K at *; omega
  have he : a+m+1+2=q*K+(2*m+1) := by unfold a; omega
  have e := critical_band (m := m) (a := a) (q := q) (by unfold m; omega) ha he
    (by unfold m q; omega) (by unfold m q; omega)
  change m < a ∧ a+m+1+2=q*K+(2*m+1) ∧
    5*(a+m+1)+3=5*q*(K+1)+(2*m+1) ∧ 4*(a+m+1) ≤ 4*q*(K+1)+(2*m+1) ∧ SquareExact m a (K+2)
  refine ⟨ha,he,?_,?_,e⟩
  all_goals rw [Nat.mul_succ _ K, Nat.mul_assoc _ q K]; have eq : 5*q+7=4*(2*m+1) := by unfold q m; omega
  all_goals omega

/-- Unified endpoint statement in the original parameters.
    The minimum for the prescribed period is exact. The last clause
    restricts every possible use of the smaller ordinary palette. -/
theorem endpoint_result {m a : Nat} (hm : 6 ≤ m) (ha : m < a)
    (he : a+m+1=(2*m-1)*(2*m+3)-4) :
    let n := a+m+1
    let L := 2*m+1
    let A := 2*a+1
    let B := n-L
    n+8=L*L ∧
    SquareCan m a (2*m+5) ∧ (∀ k, SquareCan m a k → 2*m+4 ≤ k) ∧
    SquarePeriod m a (2*m+5) ∧ (∀ k, SquarePeriod m a k → 2*m+5 ≤ k) ∧
    ∀ c : Int → Nat, (∀ x, c x < 2*m+4) →
      (∀ x y, SquareAdj m a x y → c x ≠ c y) →
      Defects n A ((B+1)*(B*(A+3))) c := by
  let L := 2*m+1
  let q := 2*m-2
  let n := a+m+1
  let K := 2*m+3
  have hL : 13 ≤ L := by unfold L; omega
  have e : L=q+3 := by unfold L q; omega
  have eK : K=L+2 := rfl
  have he' : n=(q+1)*K-4 := by
    rw [show q+1=2*m-1 by unfold q; omega]
    exact he
  have hn : n+2=q*K+L := by rw [Nat.succ_mul] at he'; omega
  have h : n+8=L*L := by
    rw [eK, e, Nat.mul_add, Nat.mul_add] at hn
    rw [e,Nat.add_mul,Nat.mul_add]
    omega
  obtain ⟨u,v⟩ := double_endpoint (by omega : 7 ≤ L) (by unfold L; omega) h
  have hp : SquarePeriod m a (2*m+5) := (period_bridge (by omega) ha).mpr u
  have can : SquareCan m a (2*m+5) := by
    obtain ⟨c,hc,hs,_⟩ := hp
    exact ⟨c,hc,hs⟩
  refine ⟨h,can,?_,hp,?_,?_⟩
  · intro k hc
    have t := strict_ordinary hm ha (by omega : 1 ≤ q) (by unfold L at *; omega) hn hc
    by_cases l : k ≤ K
    · have z := Nat.mul_le_mul_right (5*q) l
      rw [Nat.mul_left_comm K, Nat.mul_comm K q] at z
      change 5*n+3 < k*(5*q)+L at t
      omega
    unfold K at l
    omega
  · intro k hk
    obtain ⟨c,hc,per⟩ := (period_bridge (by omega) ha).mp hk
    exact v k c hc per
  intro c hc hs
  have d := endpoint_local hm ha h hc hs
  unfold Orbit.radius at d
  rw [show 2*(a+m+1)-(2*m+1)=2*a+1 by omega] at d
  exact d

end Spike
