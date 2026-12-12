import Solution.Comparison

namespace Spike.Rectangle

private theorem linked {U V P n : Nat} {A D x : Int}
    (hu : 0 < U) (hp : A*((U:Int)-1)+n=P) (hx : member U V P A D x) :
    (member U V P A D (x+n) ∨ member U V P A D (x+A)) ∧
    (member U V P A D (x-n) ∨ member U V P A D (x-A)) := by
  obtain ⟨i,hi,e⟩ := hx
  rw [Nat.mul_comm] at hi
  have div := (Nat.div_lt_iff_lt_mul hu).mpr hi
  have rem := Nat.mod_lt i hu
  have hit (r : Nat) (a : Int) (hr : r < U)
      (ha : (x+a)%P = (A*r + D*↑(i/U))%P) : member U V P A D (x+a) := by
    refine ⟨r+U*(i/U),?_,?_⟩
    · have := Nat.mul_le_mul_left U (show i/U+1 ≤ V by omega)
      rw [Nat.mul_succ] at this
      omega
    unfold point
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hu,
        Nat.div_eq_of_lt hr,Nat.zero_add]
    exact ha
  unfold point at e
  have plus (d : Int) : (x+d)%P=(A*↑(i%U)+D*↑(i/U)+d)%P := by
    rw [Int.add_emod,e,← Int.add_emod]
  constructor
  · by_cases a : i%U+1=U
    · left
      apply hit 0 _ hu
      rw [plus,show (↑(i%U):Int)=U-1 by omega,Int.natCast_zero,Int.mul_zero,
        show A*((U:Int)-1)+D*↑(i/U)+n=0+D*↑(i/U)+P by omega,Int.add_emod_right]
    · right
      apply hit (i%U+1) _ (by omega)
      rw [plus,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
      congr 1
      omega
  · by_cases a : i%U=0
    · left
      rw [Int.sub_eq_add_neg]
      apply hit (U-1) _ (by omega)
      rw [plus,a,Int.natCast_zero,Int.mul_zero,show (↑(U-1:Nat):Int)=U-1 by omega,
        show 0+D*↑(i/U)+ -(n:Int)=A*((U:Int)-1)+D*↑(i/U)-P by omega,Int.sub_emod_right]
    · right
      rw [Int.sub_eq_add_neg]
      apply hit (i%U-1) _ (by omega)
      rw [plus,show (↑(i%U-1:Nat):Int)=↑(i%U)-1 by omega, Int.mul_sub,Int.mul_one]
      congr 1
      omega

/-- The dense single-label witness from the previous construction
    has both links at every point. All its translates retain the links. -/
theorem linked_witness {m a : Nat} (hm : 6 ≤ m) (ha : m < a)
    (he : a+m+1+8=(2*m+1)*(2*m+1)) :
    let n := a+m+1
    let q := 2*m-2
    let P := boxPeriod (2*m+1) n q
    let N := boxCount q
    let S := member (3*q-2) (2*q-1) P (2*(a:Int)+1)
      (3*(n:Int)-2*(2*(m:Int)+1)-1)
    0 < P ∧ P < (2*m+4)*N ∧ SquareMulti m a N P ∧
    (∀ x, S (x+P) ↔ S x) ∧
    (∀ x y t, SquareAdj m a x y → S (x+t) → ¬S (y+t)) ∧
    (∀ x, S x → (S (x+n) ∨ S (x+(2*(a:Int)+1))) ∧
      (S (x-n) ∨ S (x-(2*(a:Int)+1)))) ∧
    (∀ z, ∃ l : List Nat, l.Nodup ∧ l.length=N ∧
      ∀ r : Nat, r ∈ l ↔ r<P ∧ S (z+r)) := by
  let L := 2*m+1
  let n := a+m+1
  let q := 2*m-2
  have hL : 5 ≤ L := by unfold L; omega
  have hq : 10 ≤ q := by unfold q; omega
  have eq : L=q+3 := by unfold L q; omega
  have hn : n+2=q*(L+2)+L := by
    change n+8=L*L at he
    rw [eq,Nat.add_mul _ 3,Nat.mul_add] at he
    rw [eq,Nat.mul_add,Nat.mul_add]
    omega
  have hz := general (n := n) (by omega : 2 ≤ q) hL hn
  obtain ⟨hu,_,hp⟩ := general_size (n := n) (by omega : 2 ≤ q) hL hn
  have cmp := (endpoint_comparison (by omega : 2 ≤ q) hL hn eq).mpr hq
  have ax : 2*(n:Int)-L = 2*(a:Int)+1 := by unfold n L; omega
  have dx : (3*(n:Int)-2*L-1)=3*(n:Int)-2*(2*(m:Int)+1)-1 := by unfold L; omega
  rw [ax,dx] at hz
  obtain ⟨per,ind,cnt⟩ := square_independent (m := m) (a := a) (by omega) ha hu hp hz
  have id : (2*(a:Int)+1)*((↑(3*q-2:Nat):Int)-1)+n=(boxPeriod L n q:Int) := by
    have en : L < n := by unfold L n; omega
    have p : 3*n-2*L-1 ≤ (3*q-1)*(2*n-L) := by omega
    unfold boxPeriod
    rw [Int.ofNat_sub (by omega : 1 ≤ (3*q-1)*(2*n-L)-(3*n-2*L-1)),
        Int.ofNat_sub p,Int.natCast_mul (3*q-1) (2*n-L),
        Int.ofNat_sub (by omega : 1 ≤ 3*q),Int.ofNat_sub (by omega : L ≤ 2*n),
        Int.ofNat_sub (by omega : 1 ≤ 3*n-2*L),Int.ofNat_sub (by omega : 2*L ≤ 3*n),
        Int.ofNat_sub (by omega : 2 ≤ 3*q),← ax]
    simp only [Int.natCast_mul,Int.cast_ofNat_Int]
    grind
  have pos : 0 < boxPeriod L n q := by unfold boxPeriod; unfold n at hp ⊢; omega
  exact ⟨pos,cmp,square_of_certified (by omega) ha hu hp hz,per,ind,
    fun _ h => linked hu id h,fun z => ⟨_,cnt z⟩⟩

end Spike.Rectangle
