import Spike.Graph
import Spike.Windows
import Joint.Double

namespace Spike.Orbit

theorem both {P : Int → Prop} (base : P 0) (step : ∀ j, P j ↔ P (j+1)) (j : Int) : P j := by
  have up (k : Nat) : P k := by
    induction k with
    | zero => exact base
    | succ k ih => exact (step k).mp ih
  have dn (k : Nat) : P (-k) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      apply (step _).mpr
      rwa [show -(↑(k+1):Int)+1= -k by omega]
  by_cases h : 0 ≤ j
  · simpa only [Int.toNat_of_nonneg h] using up j.toNat
  simpa only [Int.toNat_of_nonneg (show 0 ≤ -j by omega), Int.neg_neg] using dn (-j).toNat

theorem repeat_shift {f : Int → Int} {b a : Int} (h : ∀ i, f (i+b) = f i+a)
    (i j : Int) : f (i+j*b) = f i+j*a := by
  apply both (P := fun j => f (i+j*b) = f i+j*a) (by simp) _ j
  intro z
  rw [Int.add_mul,Int.add_mul,Int.one_mul,Int.one_mul,← Int.add_assoc,
    ← Int.add_assoc,h]
  omega

private theorem primitive (s : Int → Int) :
    ∃ J : Int → Int, J 0 = 0 ∧ ∀ j, J (j+1) = J j+s j := by
  let pos : Nat → Int := Nat.rec 0 (fun i u => u+s i)
  let neg : Nat → Int := Nat.rec 0 (fun i u => u-s (-(i+1 : Nat)))
  let J (j : Int) := if 0 ≤ j then pos j.toNat else neg (-j).toNat
  have a (k : Nat) : J k = pos k := by simp [J]
  have b (k : Nat) : J (-k) = neg k := by
    cases k with
    | zero => rfl
    | succ k =>
      unfold J
      rw [ite_eq_right (by omega),Int.neg_neg,Int.toNat_natCast]
  refine ⟨J,rfl,?_⟩
  intro j
  by_cases h : 0 ≤ j
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, j = k := ⟨j.toNat,by omega⟩
    rw [← Int.natCast_succ,a,a]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j = -(↑(k+1) : Int) := ⟨(-j-1).toNat,by omega⟩
  rw [show -(↑(k+1) : Int)+1= -k by omega,b,b]
  change neg k = neg k - s (-(↑(k+1) : Int)) + s (-(↑(k+1) : Int))
  omega

/-- Only the offsets n and 2n-L are tested, in both directions. -/
def Linked (L n : Nat) (c : Int → Nat) : Prop :=
  ∀ x, (c x = c (x+n) ∨ c x = c (x+2*n-L)) ∧
    (c x = c (x-n) ∨ c x = c (x-2*n+L))

structure Lift (L B M : Int) (c : Int → Nat) (J : Int → Int) : Prop where
  size : 11 ≤ L
  width : B = L*L-L-8
  odd : L%2 = 1
  range : B+L < M ∧ M < 2*B+L
  inc : ∀ j, J (j+1) = J j+1 ∨ J (j+1) = J j+2
  cycle : ∀ j, J (j+B) = J j+(M-L)
  carry : ∀ j v, c (j*L+(v+J j)*B) = c (v*B)
  avoid : ∀ u v, c u = c v →
    ¬((0 < v-u ∧ v-u < L) ∨ (B ≤ v-u ∧ v-u < B+L) ∨ u-v = 2*B+L-1)

theorem constant {L B : Int} {f : Int → Int}
    (hb : B = L*L-L-8) (ho : L%2 = 1)
    (u : ∀ x, f (x+B) = f x) (v : ∀ x, f (x+L) = f x) : ∀ x, f x = f 0 := by
  have shift (a : Int) (h : ∀ x, f (x+a) = f x) (x j : Int) : f (x+j*a) = f x := by
    simpa using repeat_shift (b := a) (a := 0) (f := f) (by simpa using h) x j
  have d (x : Int) : f (x+8) = f x := by
    rw [← u (x+8),show x+8+B=x+(L-1)*L by grind,shift L v]
  have half (a : Int) (h : ∀ x, f (x+2*a) = f x) (x : Int) : f (x+a) = f x := by
    have e := shift (2*a) h (x+a) (L/2)
    have eq : L=2*(L/2)+1 := by omega
    rw [show x+a+L/2*(2*a)=x+a*L by grind] at e
    exact e.symm.trans (shift L v x a)
  have one := half 1 (half 2 (half 4 d))
  intro x
  simpa using shift 1 one 0 x

theorem lift {L n : Nat} (hl : 11 ≤ L) (ho : L%2=1) (he : n+8=L*L)
    {c : Int → Nat} (hc : Proper L n (L+3) c) (h : Linked L n c) :
    ∃ x M J, Lift L ((n:Int)-L) M (fun i => c (x+i)) J := by
  let B := (n:Int)-L
  have hw : B = (L:Int)*L-L-8 := by
    unfold B
    rw [← Int.natCast_mul]
    omega
  have he' := Nat.mul_le_mul_right L hl
  have pb : 0 < B := by unfold B; omega
  let f := fun x : Int => if c x = c (x+n) then (1:Int) else 2
  have u (x : Int) : f (x+B) = f x := by
    have e : c x ≠ c (x+B) := by
      have := hc.2 x (n-L) (by unfold Ban; omega)
      rwa [show ((n-L:Nat):Int)=B by unfold B; omega] at this
    have a := (h x).1
    have b := (h (x+2*n-L)).2
    have d := hc.2 (x+n) (n-L) (by unfold Ban; omega)
    rw [show x+n+((n-L:Nat):Int)=x+2*n-L by omega] at d
    rw [show x+2*n-L-n=x+B by unfold B; omega,show x+2*n-L-2*n+L=x by omega] at b
    unfold f
    rw [show x+B+n=x+2*n-L by unfold B; omega]
    grind
  have jump (x : Int) : c (x+L+f x*B) = c x := by
    unfold f
    split
    · rw [show x+L+1*B=x+n by unfold B; omega]
      exact Eq.symm (by assumption)
    · rw [show x+L+2*B=x+2*n-L by unfold B; omega]
      exact Eq.symm ((h x).1.resolve_left (by assumption))
  have ub (x z : Int) : f (x+z*B) = f x := by
    simpa using repeat_shift (b := B) (a := 0) (f := f) (by simpa using u) x z
  have mix : ∃ x, f (x+L) ≠ f x := by
    apply Classical.byContradiction
    intro bad
    have eq := constant hw (by omega) u (fun x => Classical.byContradiction (fun e => bad ⟨x,e⟩))
    by_cases a : f 0 = 1
    · have np : Period n c := by
        intro x
        have g := jump x
        rw [eq,a,show x+L+1*B=x+n by unfold B; omega] at g
        exact g
      have g := period_bound (by omega) (by omega) hc np
      have e : n/(L+2) ≤ L-3 := by
        have t := Nat.div_mul_le_self n (L+2)
        by_cases b : L-2 ≤ n/(L+2)
        · have r := Nat.mul_le_mul_right (L+2) b
          rw [Nat.sub_mul,Nat.mul_add] at r
          omega
        omega
      have r := Nat.mul_le_mul_left (L+3) e
      rw [Nat.mul_sub,Nat.add_mul (L) 3 L] at r
      omega
    apply no_double_period hl ho he hc
    intro x
    have g := jump x
    have e : f 0 = 2 := by unfold f at *; split <;> omega
    rw [eq,e,show x+L+2*B=x+((2*n-L:Nat):Int) by unfold B; omega] at g
    exact g
  obtain ⟨x,hx⟩ := mix
  let s := fun j : Int => f (x+j*L)
  obtain ⟨J,e,d⟩ := primitive s
  have cyc (j : Int) : J (j+B) = J j+J B := by
    have per (k : Int) : s (k+B) = s k := by
      unfold s
      rw [show x+(k+B)*L=x+k*L+L*B by grind,ub]
    apply both (P := fun j => J (j+B) = J j+J B) (by simp [e]) _ j
    intro k
    rw [show k+1+B=k+B+1 by omega,d,d,per]
    omega
  have inc (j : Int) : J (j+1) = J j+1 ∨ J (j+1) = J j+2 := by
    rw [d]
    unfold s f
    split <;> omega
  have span (k : Nat) : k+3 ≤ J (k+2) ∧ J (k+2) ≤ 2*k+3 := by
    induction k with
    | zero =>
      have a : s 0 ≠ s 1 := by simpa [s] using Ne.symm hx
      have b := inc 0
      have g := inc 1
      rw [d] at b g
      have h0 := d 0
      have h1 := d 1
      rw [Int.zero_add] at h0
      rw [show (1:Int)+1=2 by decide] at h1
      change (3 : Int) ≤ J 2 ∧ J 2 ≤ 3
      omega
    | succ k ih =>
      have := inc (k+2)
      rw [Int.natCast_succ,show (k:Int)+1+2=k+2+1 by omega]
      omega
  have a := span (B-2).toNat
  rw [show (↑(B-2).toNat:Int)+2=B by unfold B; omega] at a
  -- Translate the coloring so that both increments occur at the origin.
  refine ⟨x,J B+L,J,by omega,hw,by omega,by omega,inc,?_,?_,?_⟩
  · intro j
    rw [Int.add_sub_cancel,cyc]
  · intro j v
    apply both (P := fun i => c (x+(i*L+(v+J i)*B)) = c (x+v*B)) (by simp [e]) _ j
    intro i
    have z := jump (x+i*L+(v+J i)*B)
    rw [ub] at z
    have eq : x+((i+1)*L+(v+J (i+1))*B) = x+i*L+(v+J i)*B+L+f (x+i*L)*B := by
      rw [d]; unfold s; grind
    rw [eq,z,← Int.add_assoc]
  · intro a b hab ho'
    rcases ho' with g|g|g
    · have z := hc.2 (x+a) (b-a).toNat (by unfold Ban; omega)
      rw [show x+a+((b-a).toNat : Int)=x+b by omega] at z
      exact z hab
    · have z := hc.2 (x+a) (b-a).toNat (by unfold Ban; omega)
      rw [show x+a+((b-a).toNat : Int)=x+b by omega] at z
      exact z hab
    · have z := hc.2 (x+b) (a-b).toNat (by unfold Ban; omega)
      rw [show x+b+((a-b).toNat : Int)=x+a by omega] at z
      exact z hab.symm

end Spike.Orbit
