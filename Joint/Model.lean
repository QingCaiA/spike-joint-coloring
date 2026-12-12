import Solution.Packing

namespace Spike.Gap

/-- The two cut offsets, cumulative unused space, and excess of a q-span. -/
structure Model (L q : Int) (y z p t : Int → Int) : Prop where
  size : 11 ≤ L
  width : 1 ≤ q ∧ q + 3 ≤ L
  mono : ∀ i j, i ≤ j → p i ≤ p j
  identity : ∀ i, t i = p (i+q) - p i + (y (i+q) - z (i+q)) - (y i - z i) - L + 2
  step : ∀ i, p i = p (i+1) → y i - z i ≤ y (i+1) - z (i+1) + 2
  cap : ∀ i, 1-q ≤ y i ∧ y i ≤ 2 ∧ 1-q ≤ z i ∧ z i ≤ 2
  low : ∀ i, t i < 0 → 1 ≤ y i ∧ 1 ≤ z (i+q) ∧
    t i + L + 1 ≤ 0 ∧ (y i - 1)*L ≤ -t i - L - 1 ∧
    (z (i+q) - 1)*L ≤ -t i - L - 1
  high : ∀ i, 0 ≤ t i → y i ≤ 0 ∧ z (i+q) ≤ 0 ∧
    (-y i)*L ≤ t i ∧ (-z (i+q))*L ≤ t i
  left : ∀ i, t i = -L-1 → y (i+q) ≤ 0 → (-y (i+q))*L + 1 ≤ t (i+q)
  right : ∀ i, t i = -L-1 → z i ≤ 0 → (-z i)*L + 1 ≤ t (i-q)
  strong : ∀ i, t (i-q) = -L-1 → t (i+q) = -L-1 →
    y i = -1 → z (i+q) = -1 → L+3 ≤ t i ∧ (t i = L+3 → y (i+1) = -1)
  leftNear : ∀ i, y i = 0 → p (i+q-1) - p i +
    (y (i+q-1) - z (i+q-1)) - (y i - z i) ≤ L-1
  rightNear : ∀ i, z (i+q) = 0 → p (i+q) - p (i+1) +
    (y (i+q) - z (i+q)) - (y (i+1) - z (i+1)) ≤ L-1

theorem model {L n q : Nat} {x : Int → Int}
    (r : Row L n x) (hl : 11 ≤ L) (hq : 1 ≤ q) (hw : q+3 ≤ L)
    (he : n+2 = q*(L+2)+L) :
    ∃ y z p, Model L q y z p (fun i => x (i+q) - x i - n) := by
  obtain ⟨f,g,c⟩ := r.cuts
  let y := fun i => f i - i - q
  let z := fun i => i - q - g i
  let p := fun i => x i - i*(L : Int) - f i - g i
  have eq : (n : Int)+2 = (q : Int)*(L : Int)+2*q+L := by
    have e : ((n+2 : Nat) : Int) = ↑(q*(L+2)+L : Nat) := by rw [he]
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.mul_add,
      Int.mul_comm (q : Int) 2] at e
    omega
  refine ⟨y,z,p,by omega,⟨by omega,by omega⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hij
    have h := r.pack c i (j-i).toNat
    rw [Int.toNat_of_nonneg (by omega), show i+(j-i)=j by omega, Int.sub_mul] at h
    unfold p
    omega
  · intro i
    unfold p y z
    rw [Int.add_mul]
    omega
  · intro i h
    unfold p at h
    unfold y z
    rw [Int.add_mul,Int.one_mul] at h
    have := (r.pair (show i < i+1 by omega)).1
    omega
  · intro i
    have b := r.bounds c i
    have u := r.span (show i ≤ f i-1 by omega)
    have v := r.span (show g i+1 ≤ i by omega)
    have d := r.nearR c (show f i-1 < f i by omega)
    have e := r.nearL c (show g i < g i+1 by omega)
    have limit (a : Int) (h : a*L < (n : Int)-L) : a < (q : Int)+2 := by
      by_cases hh : (q : Int)+2 ≤ a
      · have := Int.mul_le_mul_of_nonneg_right hh (show 0 ≤ (L : Int) by omega)
        rw [Int.add_mul] at this
        omega
      omega
    have := limit (f i-1-i) (by omega)
    have := limit (i-(g i+1)) (by omega)
    unfold y z
    omega
  · intro i ht
    have a := c.right i (i+q)
    have b := c.left (i+q) i
    have u := r.span (show i+q ≤ f i-1 by omega)
    have v := r.span (show g (i+q)+1 ≤ i by omega)
    have d := r.nearR c (show f i-1 < f i by omega)
    have e := r.nearL c (show g (i+q) < g (i+q)+1 by omega)
    have := (r.pair (show i < i+(q : Int) by omega)).2.1
    unfold y z
    rw [show f i-i-q-1=f i-1-(i+q) by omega,
        show i+q-(q : Int)-g (i+q)-1=i-(g (i+q)+1) by omega]
    omega
  · intro i ht
    have a := c.right i (i+q)
    have b := c.left (i+q) i
    have u := r.span (show f i ≤ i+q by omega)
    have v := r.span (show i ≤ g (i+q) by omega)
    have d := (Row.far c i).1
    have e := (Row.far c (i+q)).2
    unfold y z
    rw [show -(f i-i-q)=i+q-f i by omega,
        show -(i+q-(q : Int)-g (i+q))=g (i+q)-i by omega]
    omega
  · intro i ht h
    unfold y at *
    have u := r.span (show f (i+q) ≤ i+q+q by omega)
    have d := (Row.far c (i+q)).1
    have e := r.bounds c (i+q)
    have := (r.pair (show i < f (i+q) by omega)).2.2
    rw [show -(f (i+q)-(i+q)-q)=i+q+q-f (i+q) by omega]
    omega
  · intro i ht h
    unfold z at *
    have u := r.span (show i-q ≤ g i by omega)
    have d := (Row.far c i).2
    have e := r.bounds c i
    have := (r.pair (show g i < i+q by omega)).2.2
    rw [show -(i-q-g i)=g i-(i-q) by omega,show i-(q : Int)+q=i by omega]
    omega
  · intro i ha hb hy hz
    unfold y at hy
    unfold z at hz
    rw [Int.sub_add_cancel] at ha
    unfold y
    by_cases h : (L : Int)+3 < x (i+q)-x i-n
    · omega
    have far := (Row.far c i).1
    have far' := (Row.far c (i+q)).2
    have hf : f i = i+q-1 := by omega
    have hg : g (i+q) = i+1 := by omega
    rw [hf] at far
    rw [hg] at far'
    have hi := r.bounds c i
    have hi' := r.bounds c (i+q)
    have u := (r.pair (show i < i+1 by omega)).1
    have v := (r.pair (show i+q-1 < i+q by omega)).1
    have w := (r.pair (show i-q < i+1 by omega)).2.1
    have a := c.left (i+1) (i-q)
    have b := c.left i (i-q)
    have d := c.right (i+1) (i+q-1)
    have e := (r.pair (show i+1 < i+q+q by omega)).2.2
    have s := r.pack c i 1
    simp only [Int.natCast_one,Int.one_mul] at s
    omega
  · intro i h
    unfold y at h
    have d := r.nearR c (show i+q-1 < f i by omega)
    unfold p y z
    rw [Int.sub_mul,Int.add_mul,Int.one_mul]
    omega
  · intro i h
    unfold z at h
    have d := r.nearL c (show g (i+q) < i+1 by omega)
    unfold p y z
    rw [Int.add_mul,Int.add_mul,Int.one_mul]
    omega

end Spike.Gap
