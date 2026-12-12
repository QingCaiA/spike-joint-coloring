import Joint.Model

namespace Spike.Gap

variable {L q : Int} {y z p t : Int → Int}

private theorem unit {a b : Int} (h : 0 ≤ a) (hl : 0 < L)
    (h₁ : a*L ≤ b) (h₂ : b < L) : a = 0 := by
  by_cases e : 1 ≤ a
  · have := Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt hl)
    rw [Int.one_mul] at this
    omega
  omega

theorem Model.small (M : Model L q y z p t) {i : Int} (h : 0 ≤ t i) (u : t i < L) :
    y i = 0 ∧ z (i+q) = 0 := by
  obtain ⟨a,b,c,d⟩ := M.high i h
  have hl := M.size
  have := unit (by omega) (by omega) c u
  have := unit (by omega) (by omega) d u
  omega

theorem Model.tight (M : Model L q y z p t) {i : Int} (h : t i = -L-1) :
    y i = 1 ∧ z (i+q) = 1 := by
  have hl := M.size
  obtain ⟨a,b,_,c,d⟩ := M.low i (by omega)
  have := unit (by omega) (by omega) c (by omega)
  have := unit (by omega) (by omega) d (by omega)
  omega

private theorem mid {a b : Int} (hl : 11 ≤ L) (h : 0 ≤ a) (u : a*L ≤ b) :
    2*a ≤ b ∧ (L ≤ b → L + 2*(a-1) ≤ b) := by
  have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ L by omega) h
  by_cases ha : 1 ≤ a
  · have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ L by omega)
      (show 0 ≤ a-1 by omega)
    rw [Int.sub_mul a 1 L,Int.one_mul] at this
    omega
  omega

private theorem Model.narrow (M : Model L q y z p t) {j : Int}
    (h : p (j+q) - p j ≤ 2*L - 9) :
    (0 ≤ t j → y j = 0 ∧ z (j+q) = 0) ∧ 0 ≤ y j ∧ 0 ≤ z (j+q) := by
  have hl := M.size
  by_cases hj : t j < 0
  · have := M.low j hj
    omega
  have ⟨a,b,c,d⟩ := M.high j (by omega)
  have := mid hl (by omega) c
  have := mid hl (by omega) d
  have := M.identity j
  have := M.cap j
  have := M.cap (j+q)
  have e := M.small (i := j) (by omega) (by omega)
  omega

private theorem Model.before (M : Model L q y z p t) {j : Int}
    (h : t j < 0) (u : 0 ≤ y (j+q)) :
    z (j+q) = 1 ∧ 2 + y (j+q) ≤ y j-z j ∧ (y j-z j = 2 → t j = -L-1) := by
  have hl := M.size
  have hw := M.width
  have := M.identity j
  have := M.cap j
  have := M.cap (j+q)
  have := M.mono j (j+q) (by omega)
  have ⟨_,_,_,_,d⟩ := M.low j h
  by_cases hh : z (j+q) = 2
  · rw [hh] at d
    simp only [show (2:Int)-1=1 by decide,Int.one_mul] at d
    omega
  omega

private theorem Model.after (M : Model L q y z p t) {j : Int}
    (h : t j < 0) (u : 0 ≤ z j) :
    y j = 1 ∧ y (j+q)-z (j+q) ≤ -2 - z j ∧
      (y (j+q)-z (j+q) = -2 → t j = -L-1) := by
  have hl := M.size
  have hw := M.width
  have := M.identity j
  have := M.cap j
  have := M.cap (j+q)
  have := M.mono j (j+q) (by omega)
  have ⟨_,_,_,c,_⟩ := M.low j h
  by_cases hh : y j = 2
  · rw [hh] at c
    simp only [show (2:Int)-1=1 by decide,Int.one_mul] at c
    omega
  omega

/-- Two fully packed outside spans and a small central excess. -/
private structure Bridge (L q : Int) (y z p t : Int → Int) (i : Int) : Prop where
  core : Model L q y z p t
  lo : 0 ≤ t i
  west : p (i-q) = p i
  east : p (i+q) = p (i+q+q)
  room : p (i+q) - p i ≤ 2*L-9
  start : y i = 0 ∧ z i = 1
  finish : y (i+q) = 1 ∧ z (i+q) = 0

namespace Bridge
variable {i : Int} (B : Bridge L q y z p t i)
include B

private theorem narrow {j : Int} (a : i-q ≤ j) (b : j ≤ i+q) :
    (0 ≤ t j → y j = 0 ∧ z (j+q) = 0) ∧ 0 ≤ y j ∧ 0 ≤ z (j+q) := by
  have := B.core.mono _ _ a
  have := B.core.mono (j+q) (i+q+q) (by omega)
  have := B.west
  have := B.east
  have := B.room
  exact B.core.narrow (by omega)

private theorem pair {j : Int} (a : i-q ≤ j) (b : j ≤ i) (h : 0 ≤ t j) :
    t (j+q) < 0 := by
  have := B.core.width
  have := (B.narrow a (by omega)).1 h
  by_cases e : 0 ≤ t (j+q)
  · have := (B.narrow (j := j+q) (by omega) (by omega)).1 e
    have := B.core.cap j
    have := B.core.cap (j+q+q)
    have := B.core.identity j
    have := B.core.identity (j+q)
    have := B.core.mono _ _ a
    have := B.core.mono (j+q+q) (i+q+q) (by omega)
    have := B.west
    have := B.east
    have := B.room
    omega
  omega

private theorem step {j : Int} (a : i-q ≤ j) (b : j < i) :
    y j-z j ≤ y (j+1)-z (j+1)+2 ∧
    y (j+q+q)-z (j+q+q) ≤ y (j+1+q+q)-z (j+1+q+q)+2 := by
  have := B.core.mono _ _ a
  have := B.core.mono (j+1) i (by omega)
  have := B.core.mono j (j+1) (by omega)
  have := B.core.mono (i+q) (j+q+q) (by omega)
  have := B.core.mono (j+q+q+1) (i+q+q) (by omega)
  have := B.core.mono (j+q+q) (j+q+q+1) (by omega)
  have := B.west
  have := B.east
  rw [show j+1+q+q = j+q+q+1 by omega]
  exact ⟨B.core.step _ (by omega),B.core.step _ (by omega)⟩

private theorem boundaries :
    p (i+q-1) - p i ≤ L-3 ∧ p (i+q) - p (i+1) ≤ L-3 ∧ t (i-q+1) < 0 := by
  have w := B.core.width
  have u := B.start
  have v := B.finish
  have h : 0 ≤ t (i-1) := by
    have e := (B.step (j := i-1) (by omega) (by omega)).1
    rw [Int.sub_add_cancel] at e
    by_cases lt : t (i-1) < 0
    · have hp := (B.narrow (j := i-1+q) (by omega) (by omega)).2.1
      have := B.core.before lt hp
      omega
    omega
  have hz := ((B.narrow (j := i-1) (by omega) (by omega)).1 h).2
  have hs := B.pair (j := i-1) (by omega) (by omega) h
  rw [show i-1+q=i+q-1 by omega] at hz hs
  have hy := (B.core.low _ hs).1
  have a := B.core.leftNear i u.1
  have ht : 0 ≤ t (i+1) := by
    have e := (B.step (j := i-q) (by omega) (by omega)).2
    rw [show i-q+q+q=i+q by omega,show i-q+1+q+q=i+1+q by omega] at e
    by_cases lt : t (i+1) < 0
    · have b := (B.narrow (j := i+1-q) (by omega) (by omega)).2.2
      rw [Int.sub_add_cancel] at b
      have := B.core.after lt b
      omega
    omega
  have hs' : t (i-q+1) < 0 := by
    by_cases e : 0 ≤ t (i-q+1)
    · have := B.pair (j := i-q+1) (by omega) (by omega) e
      rw [show i-q+1+q=i+1 by omega] at this
      omega
    omega
  have hz' := (B.core.low _ hs').2.1
  rw [show i-q+1+q=i+1 by omega] at hz'
  have hy' := ((B.narrow (j := i+1) (by omega) (by omega)).1 ht).1
  have b := B.core.rightNear i v.2
  omega

/-- A transition from a short span to a long one would force the
    isolated forbidden distance on one side of the transition. -/
private theorem transition {j : Int} (a : i-q+1 ≤ j) (b : j < i)
    (s : t j < 0) (h : 0 ≤ t (j+1)) : False := by
  have w := B.core.width
  have u := B.start
  have v := B.finish
  have step := B.step (j := j) (by omega) b
  have hy := (B.narrow (j := j+q) (by omega) (by omega)).2.1
  have ls := B.core.before s hy
  have hi : j+1 < i := by
    by_cases e : j+1 = i
    · rw [e] at step
      omega
    omega
  have rhs := B.pair (j := j+1) (by omega) (by omega) h
  have e := (B.narrow (j := j+1) (by omega) (by omega)).1 h
  have rs := B.core.after rhs (by omega)
  have caps := B.boundaries
  have p₁ := B.core.mono (i-q) (j+1) (by omega)
  have p₂ := B.core.mono (j+1+q) (i+q-1) (by omega)
  have p₃ := B.core.mono (i+1) (j+q) (by omega)
  have p₄ := B.core.mono (j+q+q) (i+q+q) (by omega)
  have := B.west
  have := B.east
  have := B.core.identity (j+1)
  have rh : 0 ≤ t (j+q) := by
    by_cases ee : t (j+q) < 0
    · have := (B.core.low _ ee).1
      omega
    omega
  have := B.core.identity (j+q)
  have forced : t (j+1+q) = -L-1 := by omega
  have c := B.core.right _ forced (by omega)
  rw [Int.add_sub_cancel, e.2] at c
  simp only [Int.neg_zero,Int.zero_mul] at c
  omega

private theorem impossible : False := by
  have w := B.core.width
  have init := B.boundaries
  have chain (k : Nat) (hk : i-q+1+k ≤ i) : t (i-q+1+k) < 0 := by
    induction k with
    | zero => simpa using init.2.2
    | succ k ih =>
      rw [Int.natCast_succ,← Int.add_assoc] at hk ⊢
      by_cases h : 0 ≤ t (i-q+1+k+1)
      · exact False.elim (B.transition (by omega) (by omega) (ih (by omega)) h)
      omega
  have e : i-q+1+(↑(q-1).toNat : Int) = i := by omega
  have := chain (q-1).toNat (by omega)
  rw [e] at this
  have := B.lo
  omega

end Bridge
theorem Model.moderate (M : Model L q y z p t) {i : Int} (hu : t i < 2*L) :
    -1 ≤ y i ∧ -1 ≤ z (i+q) := by
  by_cases h : t i < 0
  · have := M.low i h
    omega
  have hl := M.size
  obtain ⟨_,_,c,d⟩ := M.high i (by omega)
  have lim (a : Int) (e : (-a)*L ≤ t i) : -1 ≤ a := by
    by_cases b : 2 ≤ -a
    · have := Int.mul_le_mul_of_nonneg_right b (show 0 ≤ L by omega)
      omega
    omega
  exact ⟨lim _ c,lim _ d⟩

/-- A small positive surplus cannot be used on both sides.
    This conclusion uses no periodicity. -/
theorem Model.no_sharing (M : Model L q y z p t) (i : Int)
    (h : 0 ≤ t i) (hs : t i < L-4)
    (a : t (i-q) = -L-1) (b : t (i+q) = -L-1)
    (c : t (i-q-q) < 2*L) (d : t (i+q+q) < 2*L) : False := by
  have hl := M.size
  have w := M.width
  have e := M.small h (by omega)
  have l := M.tight a
  have r := M.tight b
  have u := M.moderate c
  have v := M.moderate d
  have x := M.identity (i-q)
  rw [Int.sub_add_cancel] at l x u
  have := M.identity i
  have := M.identity (i+q)
  have := M.mono (i-q) i (by omega)
  have := M.mono (i+q) (i+q+q) (by omega)
  have B : Bridge L q y z p t i :=
    ⟨M,h,by omega,by omega,by omega,by omega,by omega⟩
  exact B.impossible

end Spike.Gap
