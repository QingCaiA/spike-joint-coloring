import Solution.Cover
import Solution.Border

namespace Spike.Rectangle

/- Two column strips of widths U have different lower endpoints, -d and 0.
   Descent in the second lattice direction stops in one of these strips. -/
private theorem descend {A B U V W H P X Y d M x : Int}
    (hu : 0 < U) (hv : 1 ≤ V) (hp : 0 < P)
    (hw : 0 ≤ W) (hw' : W < 2*U) (hh : V ≤ H)
    (hd : 0 ≤ d) (hx : H - (V-1) + d ≤ X)
    (hy : H - (V-1) ≤ Y) (hd' : H ≤ Y+d)
    (hwx : W < U → H ≤ X ∧ H ≤ Y)
    (ha : (U+1)*A-B = P+1) (hb : 2*U*A+(V-1)*B = 3*P)
    (hm : W*A+H*B=M*P) :
    ∃ i j k : Int, A*i+B*j=x+P*k ∧
      ((0 ≤ i ∧ i < U ∧ 0 ≤ j+d ∧ j+d < X) ∨
       (U ≤ i ∧ i < 2*U ∧ 0 ≤ j ∧ j < Y)) := by
  let ok := fun i j : Int => 0 ≤ i ∧ i < 2*U ∧ (i < U → 0 ≤ j+d) ∧ (U ≤ i → 0 ≤ j)
  have step (r : Nat) (i j k : Int) (hr : j+d < r)
      (hi : ok i j) (he : A*i+B*j=x+P*k) :
      ∃ u v w : Int, A*u+B*v=x+P*w ∧
        ((0 ≤ u ∧ u < U ∧ 0 ≤ v+d ∧ v+d < X) ∨
         (U ≤ u ∧ u < 2*U ∧ 0 ≤ v ∧ v < Y)) := by
    induction r generalizing i j k with
    | zero => unfold ok at hi; omega
    | succ r ih =>
      unfold ok at hi
      by_cases done : (i < U ∧ j+d < X) ∨ (U ≤ i ∧ j < Y)
      · exact ⟨i,j,k,he,by omega⟩
      by_cases h : W ≤ i
      · refine ih (i-W) (j-H) (k-M) (by omega) ?_ ?_
        · unfold ok
          by_cases hwU : W < U
          · have := hwx hwU; omega
          · omega
        · grind
      · refine ih (i-W+2*U) (j-H+(V-1)) (k-M+3) (by omega) ?_ ?_
        · unfold ok; omega
        · grind
  let z := x%P-P
  let s := ((U+1)*z)/(2*U)
  let i := (U+1)*z-2*U*s
  let j := -z-(V-1)*s
  have hz : z < 0 := Int.sub_neg_of_lt (Int.emod_lt_of_pos x hp)
  have hs : s < 0 := by
    apply (Int.ediv_lt_iff_lt_mul (by omega : 0 < 2*U)).mpr
    rw [Int.zero_mul]
    exact Int.mul_neg_of_pos_of_neg (by omega) hz
  have hj : 0 ≤ j := by
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ V-1 by omega) (show s ≤ 0 by omega)
    unfold j
    omega
  refine step (j+d+1).toNat i j (z-3*s-x/P-1) (by omega) ?_ ?_
  · have e : i = ((U+1)*z)%(2*U) := (Int.emod_def _ _).symm
    have := Int.emod_nonneg ((U+1)*z) (show 2*U ≠ 0 by omega)
    have := Int.emod_lt_of_pos ((U+1)*z) (show 0 < 2*U by omega)
    unfold ok
    omega
  · have hz' : z = x-P*(x/P)-P := by unfold z; rw [Int.emod_def]
    have h1 := congrArg (fun t => t*z) ha
    have h2 := congrArg (fun t => t*s) hb

    unfold i j
    grind

private theorem same_cell {u v V : Int} (hv : 0 < V) (he : u/V = v/V) :
    -V < u-v ∧ u-v < V := by
  have a := Int.emod_lt_of_pos u hv
  have b := Int.emod_nonneg u (show V ≠ 0 by omega)
  have c := Int.emod_lt_of_pos v hv
  have d := Int.emod_nonneg v (show V ≠ 0 by omega)
  rw [Int.emod_def,he] at a b
  rw [Int.emod_def] at c d
  omega

private theorem columns {L n U V P a b : Nat} {A B W H d M : Int}
    (hu : 0 < U) (hv : 0 < V) (hl : L < n) (hp : 2*n ≤ P)
    (cf : certified L n U V P A B)
    (hw : 0 ≤ W) (hw' : W < 2*(U : Int)) (hh : (V : Int) ≤ H)
    (hd : 0 ≤ d) (hx : H - (V-1 : Int) + d ≤ (a : Int)*V)
    (hy : H - (V-1 : Int) ≤ (b : Int)*V) (hd' : H ≤ (b : Int)*V+d)
    (hwx : W < (U : Int) → H ≤ (a : Int)*V ∧ H ≤ (b : Int)*V)
    (ha : (↑U+1)*A-B = (P : Int)+1) (hb : 2*↑U*A+(↑V-1)*B = 3*(P : Int))
    (hm : W*A+H*B=M*(P : Int)) : Can L n (a+b) := by
  have hv' : 0 < (V : Int) := by omega
  have rep (x : Int) : ∃ c : Nat, ∃ i j k : Int, c < a+b ∧ A*i+B*j=x+P*k ∧
      ((c < a ∧ 0 ≤ i ∧ i < U ∧ (j+d)/V = c) ∨
       (a ≤ c ∧ U ≤ i ∧ i < 2*↑U ∧ j/V = (c : Int)-a)) := by
    obtain ⟨i,j,k,e,h|h⟩ := descend (x := x) (by omega) (by omega) (by omega)
      hw hw' hh hd hx hy hd' hwx ha hb hm
    · have := (Int.ediv_lt_iff_lt_mul hv').mpr h.2.2.2
      have := Int.ediv_nonneg h.2.2.1 (show 0 ≤ (V : Int) by omega)
      exact ⟨((j+d)/V).toNat,i,j,k,by omega,e,.inl (by omega)⟩
    · have := (Int.ediv_lt_iff_lt_mul hv').mpr h.2.2.2
      have := Int.ediv_nonneg h.2.2.1 (show 0 ≤ (V : Int) by omega)
      exact ⟨a+(j/V).toNat,i,j,k,by omega,e,.inr (by omega)⟩
  let c := fun x => (rep x).choose
  refine ⟨c, fun x => ?_, ?_⟩
  · obtain ⟨_,_,_,hc,_⟩ := (rep x).choose_spec
    exact hc
  intro x t ht heq
  let y := x+t
  have h : (rep x).choose = (rep y).choose := heq
  obtain ⟨i,j,k,_,e,s⟩ := (rep x).choose_spec
  obtain ⟨i',j',k',_,e',s'⟩ := (rep y).choose_spec
  have hi : -(U : Int) < i'-i ∧ i'-i < (U : Int) := by omega
  have hj : -(V : Int) < j'-j ∧ j'-j < (V : Int) := by
    by_cases hlt : (rep x).choose < a
    · have := same_cell (u := j'+d) (v := j+d) hv' (by omega)
      omega
    · exact same_cell hv' (by omega)
  have ban := (cf _ _ hi.1 hi.2 hj.1 hj.2).2
  have ht' : (t : Int) < P := by unfold Ban at ht; omega
  have e'' : A*(i'-i)+B*(j'-j) = t+(P : Int)*(k'-k) := by
    rw [Int.mul_sub,Int.mul_sub,Int.mul_sub]
    have : y = x+t := rfl
    omega
  rw [e'',Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) ht',Int.toNat_natCast] at ban
  exact ban ht



/-- A two-column upper bound. t chooses a lattice representative and d shifts
    the first stack down by d rows relative to the second. -/
theorem stagger {m a q u v : Nat} (hm : 2 ≤ m) (ha : m < a) (hq : 2 ≤ q)
    (hn : a+m+1+2 = q*(2*m+3)+(2*m+1)) (t d : Int) :
    let K : Int := 2*(m : Int)+3
    let U : Int := 3*(q : Int)-2
    let V : Int := 2*(q : Int)-1
    let W := 3*(q : Int)+1-K+2*U*t
    let H := (q : Int)*K+q-3+(V-1)*t
    0 ≤ W → W < 2*U → V ≤ H → 0 ≤ d →
    H-(V-1)+d ≤ u*V → H-(V-1) ≤ v*V → H ≤ v*V+d →
    (W < U → H ≤ u*V ∧ H ≤ v*V) → SquareCan m a (u+v) := by
  dsimp only
  intro hw hw' hh hd hx hy hd' hwx
  let n := a+m+1
  let L := 2*m+1
  have hL : 5 ≤ L := by unfold L; omega
  have he : n+2 = q*(L+2)+L := hn
  obtain ⟨hu,hv,hp⟩ := general_size hq hL he
  have hu' : ((3*q-2 : Nat) : Int) = 3*(q : Int)-2 := by omega
  have hv' : ((2*q-1 : Nat) : Int) = 2*(q : Int)-1 := by omega
  have h₁ := Nat.mul_le_mul_right (L+2) hq
  have h₂ := Nat.mul_le_mul_right (2*n-L) (show 5 ≤ 3*q-1 by omega)
  have h₃ : ((n+2 : Nat) : Int) = ↑(q*(L+2)+L : Nat) := by rw [he]
  simp only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int] at h₃
  have h₄ : (L : Int) = 2*(m : Int)+1 := by unfold L; omega
  apply (square_can_iff hm ha).mpr
  refine columns (H := (q : Int)*(2*(m : Int)+3)+q-3+(2*(q : Int)-1-1)*t) (M := (m : Int)+3+3*t) hu hv (by omega) hp (general hq hL he)
    hw ?_ ?_ hd ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hu']; exact hw'
  · rw [hv']; exact hh
  · rw [hv']; exact hx
  · rw [hv']; exact hy
  · rw [hv']; exact hd'
  · rw [hu',hv']; exact hwx
  all_goals
    simp only [hu', hv', Int.ofNat_sub (show 1 ≤ (3*q-1)*(2*n-L)-(3*n-2*L-1) by omega),
      Int.ofNat_sub (show 3*n-2*L-1 ≤ (3*q-1)*(2*n-L) by omega),
      Int.ofNat_sub (show 1 ≤ 3*q by omega),Int.ofNat_sub (show L ≤ 2*n by omega),
      Int.ofNat_sub (show 1 ≤ 3*n-2*L by omega),Int.ofNat_sub (show 2*L ≤ 3*n by omega),
      Int.natCast_mul,Int.cast_ofNat_Int]
    grind

/-- A band with the exact ordinary answer K+5. -/
theorem band {m a q : Nat} (hm : 2 ≤ m) (ha : m < a) (hq : 2 ≤ q)
    (hn : a+m+1+2 = q*(2*m+3)+(2*m+1))
    (lo : 16*q+8 < 3*(2*m+1)) (hi : 2*m+1+3 ≤ 6*q) :
    SquareExact m a (2*m+8) := by
  constructor
  · rw [show 2*m+8=m+4+(m+4) by omega]
    have hmul := Int.mul_nonneg (show 0 ≤ (q : Int) by omega)
      (show 0 ≤ (m : Int) by omega)
    apply stagger hm ha hq hn 1 ((m : Int)-1-2*q)
    all_goals try simp only [Int.natCast_add,Int.cast_ofNat_Int,Int.mul_one]
    all_goals grind
  · intro k hc
    have h := square_border (b := 1) hm ha (by omega : 0 < q) hn
      ((fold_bridge hm ha).mpr (one_iff.mp ((square_can_iff hm ha).mp hc)))
    rw [Nat.mul_one] at h
    apply Nat.le_of_not_gt
    intro hlt
    have hh := Nat.mul_le_mul_right (4*q) (show k ≤ 2*m+3+4 by omega)
    rw [Nat.add_mul, Nat.mul_left_comm (2*m+3),Nat.mul_comm (2*m+3) q] at hh
    omega

end Spike.Rectangle
