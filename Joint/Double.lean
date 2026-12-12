import Spike.Count

namespace Spike

/- Walk around the cycle A = 2n - L in order of the doubled coordinate.
   This is a section of y = 2x (mod A) on nonnegative y. -/
private def halfCycle (A y : Nat) : Int :=
  if y % 2 = 0 then ↑(y/2) else ↑((y + A)/2)

private theorem halfCycle_period {A : Nat} {c : Int → Nat}
    (ho : A % 2 = 1) (hp : Period A c) (i : Nat) :
    c (halfCycle A (i+A)) = c (halfCycle A i) := by
  have e : halfCycle A (i+A) = halfCycle A i ∨
      halfCycle A (i+A) = halfCycle A i + A := by
    unfold halfCycle
    split <;> split <;> omega
  rcases e with e|e
  · rw [e]
  · rw [e, hp]

private theorem double_nonban {L n k : Nat} {c : Int → Nat}
    (hc : Proper L n k c) {x y : Int} (he : c x = c y) :
    ¬ Ban L n (y-x).natAbs := by
    intro h
    by_cases hle : x ≤ y
    · have := hc.2 x _ h
      rw [show x + ((y-x).natAbs : Int) = y by omega] at this
      exact this he
    · have := hc.2 y _ h
      rw [show y + ((y-x).natAbs : Int) = x by omega] at this
      exact this he.symm

private theorem halfCycle_gap {L n k A : Nat} {c : Int → Nat}
    (hl : 5 ≤ L) (ho : L % 2 = 1) (hn : L < n) (ha : A = 2*n-L)
    (hc : Proper L n k c) (hp : Period A c) {i j : Nat} (hij : i < j)
    (he : c (halfCycle A i) = c (halfCycle A j)) :
    L+2 ≤ j-i ∧ ((j-i)%2 = 0 → 2*L ≤ j-i) := by
  have ban := double_nonban hc he
  have alt := double_nonban hc ((hp _).trans he)
  let d := halfCycle A j - halfCycle A i
  have rep : (2*d = (j : Int)-i ∧ (j-i)%2 = 0) ∨
      ((2*d = (j : Int)-i+A ∨ 2*d = (j : Int)-i-A) ∧ (j-i)%2 = 1) := by
    unfold d halfCycle
    split <;> split <;> omega
  change ¬ Ban L n d.natAbs at ban
  rw [show halfCycle A j - (halfCycle A i + A) = d-A by unfold d; omega] at alt
  unfold Ban at ban alt
  rcases rep with he | ⟨he|he,hr⟩
  · clear alt
    omega
  · clear ban
    omega
  · clear alt
    omega

/- A chain of s hits has s-1 successive gaps. If the parity of the
   span differs from that of s-1, one gap costs at least 2L. -/
private theorem chain_span {L m : Nat} {w : Nat → Nat} (hl : 5 ≤ L)
    (hw : ∀ i, w i ≤ 1)
    (sep : ∀ i j, i < j → 0 < w i → 0 < w j →
      L+2 ≤ j-i ∧ ((j-i)%2 = 0 → 2*L ≤ j-i))
    (hm : 0 < total m w) :
    ∃ i j, i ≤ j ∧ j < m ∧ 0 < w i ∧ 0 < w j ∧
      total m w * (L+2) ≤ j-i+(L+2) ∧
      ((j-i)%2 = total m w % 2 → total m w * (L+2) + (L-2) ≤ j-i+(L+2)) := by
  induction m with
  | zero => rw [total_zero] at hm; omega
  | succ m ih =>
    rw [total_step] at hm ⊢
    have := hw m
    by_cases h : 0 < total m w
    · obtain ⟨i,j,hij,hj,hi',hj',hb,hpar⟩ := ih h
      by_cases he : 0 < w m
      · obtain ⟨hs,hp⟩ := sep j m hj hj' he
        refine ⟨i,m,by omega,by omega,hi',he,?_⟩
        rw [show w m = 1 by omega, Nat.succ_mul]
        omega
      · rw [show w m = 0 by omega, Nat.add_zero]
        exact ⟨i,j,hij,by omega,hi',hj',hb,hpar⟩
    · refine ⟨m,m,by omega,by omega,by omega,by omega,?_⟩
      rw [show total m w + w m = 1 by omega, Nat.one_mul]
      omega

private theorem chain_cycle {L A T : Nat} {w : Nat → Nat} (hl : 5 ≤ L)
    (ho : A%2 = 1) (ht : 0 < T) (he : T%2 = 0)
    (ha : A < T*(L+2)+(L-2)) (hp : ∀ i, w (i+A) = w i)
    (hw : ∀ i, w i ≤ 1)
    (sep : ∀ i j, i < j → 0 < w i → 0 < w j →
      L+2 ≤ j-i ∧ ((j-i)%2 = 0 → 2*L ≤ j-i)) :
    total A w ≤ T-1 := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨i,j,hij,hj,hi',hj',hb,hpar⟩ := chain_span (m := A) hl hw sep (by omega)
  obtain ⟨hs,hp'⟩ := sep j (i+A) (by omega) hj' (by rwa [hp])
  by_cases h : total A w = T
  · rw [h] at hb hpar
    omega
  · have := Nat.mul_le_mul_right (L+2) (show T+1 ≤ total A w by omega)
    rw [Nat.succ_mul] at this
    omega

private theorem one_color {k a : Nat} (h : a < k) :
    total k (fun i => if a = i then 1 else 0) = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total_step]
    by_cases e : a = k
    · rw [ite_eq_left e, tot_eq (a := 0) (fun i hi => ite_eq_right (by omega))]
      simp
    · rw [ite_eq_right e, ih (by omega)]

/-- On the cycle of length 2n-L the gap in doubled coordinates is at
    least L+2, and every even gap is at least 2L. An even threshold T
    therefore incurs an extra L-2 units of length. -/
theorem double_period_bound {L n k T : Nat} {c : Int → Nat}
    (hl : 5 ≤ L) (ho : L % 2 = 1) (hn : L < n)
    (ht : 0 < T) (he : T % 2 = 0) (ha : 2*n-L < T*(L+2)+(L-2))
    (hc : Proper L n k c) (hp : Period (2*n-L) c) :
    2*n-L ≤ k*(T-1) := by
  let A := 2*n-L
  let w (a i : Nat) := if c (halfCycle A i) = a then 1 else 0
  have odd : A % 2 = 1 := by unfold A; omega
  have bound (a : Nat) (_ : a < k) : total A (w a) ≤ T-1 := by
    apply chain_cycle hl odd ht he ha
    · intro i
      unfold w
      rw [halfCycle_period odd hp]
    · intro i
      unfold w
      split <;> omega
    · intro i j hij hi hj
      apply halfCycle_gap hl ho hn rfl hc hp hij
      unfold w at hi hj
      split at hi <;> split at hj <;> first | omega | grind
  have h := (tot_bound bound).1
  rw [tot_swap k A w, tot_eq (a := 1) (fun i _ => one_color (hc.1 (halfCycle A i))),
    Nat.mul_one] at h
  exact h

/-- At the critical endpoint, period 2n-L cannot realize the smaller
    of the two candidate palettes. -/
theorem no_double_period {L n : Nat} (hl : 11 ≤ L) (ho : L % 2 = 1)
    (hn : n+8 = L*L) {c : Int → Nat} (hc : Proper L n (L+3) c)
    (hp : Period (2*n-L) c) : False := by
  have h := Nat.mul_le_mul_right L hl
  have hcap := double_period_bound (T := 2*L-6) (by omega) ho (by omega)
    (by omega) (by omega) (by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_assoc 2 L L]
      omega) hc hp
  rw [show 2*L-6-1 = 2*L-7 by omega, Nat.mul_sub, Nat.add_mul,
      ← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc] at hcap
  omega

end Spike
