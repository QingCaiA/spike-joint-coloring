import Joint.Collision
import Solution.Sums

namespace Spike.Orbit

private theorem mass {f g : Int → Int} (b : Nat) (h : ∀ i : Int, 0 ≤ i → i < b → f i ≤ g i) :
    isum b f ≤ isum b g ∧ (isum b g ≤ isum b f → ∀ i : Int, 0 ≤ i → i < b → f i = g i) := by
  induction b with
  | zero => simp [isum] <;> omega
  | succ b ih =>
    obtain ⟨l,e⟩ := ih (fun i a c => h i a (by omega))
    have := h b (by omega) (by omega)
    rw [isum,isum]
    refine ⟨by omega,?_⟩
    intro h' i hi hi'
    by_cases u : i=b
    · subst i; omega
    exact e (by omega) i hi (by omega)

private theorem range_sum {s : Int → Int} (h : ∀ i, 1 ≤ s i ∧ s i ≤ 2) (b : Nat) :
    b ≤ isum b s ∧ isum b s ≤ 2*b := by
  induction b with
  | zero => simp [isum] <;> omega
  | succ b ih =>
    have := h b
    rw [isum]
    omega

private theorem plateau {s : Int → Int} {b : Nat} {B D V : Int} (hb : B = b)
    (pb : 0 < B) (pd : 0 < D) (hd : D=B*V)
    (h : ∀ i, 1 ≤ s i ∧ s i ≤ 2)
    (mono : ∀ x, 0 ≤ x → x < (B+1)*D → s x ≤ s (x+B)) :
    ∃ z, 0 ≤ z ∧ z+D ≤ (B+1)*D ∧ ∀ j, 0 ≤ j → j < D → s (z+j) = s (z+j%B) := by
  have le (x y : Int) (a : 0 ≤ x) (e : x ≤ y) (_u : y ≤ (B+1)*D+B)
      (w : B ∣ y-x) (stop : y-B < (B+1)*D) : s x ≤ s y := by
    obtain ⟨k,hk⟩ := w
    have pos : 0 ≤ k := by
      by_cases n : k < 0
      · have := Int.mul_neg_of_pos_of_neg pb n
        omega
      omega
    have go (i : Nat) (hi : (i : Int) ≤ k) : s x ≤ s (x+B*i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Int.natCast_succ,Int.mul_add,Int.mul_one,← Int.add_assoc]
        have m := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt pb)
        have := Int.mul_nonneg (Int.le_of_lt pb) (show 0 ≤ (i : Int) by omega)
        rw [Int.natCast_succ,Int.mul_add,Int.mul_one] at m
        exact Int.le_trans (ih (by omega)) (mono _ (by omega) (by omega))
    have g := go k.toNat (by omega)
    rwa [Int.toNat_of_nonneg pos,show x+B*k=y by omega] at g
  let f := fun j i => s (j*D+i)
  have stable : ∃ j, 0 ≤ j ∧ j ≤ B ∧ isum b (f (j+1)) ≤ isum b (f j) := by
    apply Classical.byContradiction
    intro bad
    have grow (k : Nat) (hk : k ≤ b+1) : B+k ≤ isum b (f k) := by
      induction k with
      | zero =>
        have := range_sum (s := f 0) (fun _ => h _) b
        simpa [hb] using this.1
      | succ k ih =>
        have e := ih (by omega)
        have e' : ¬ isum b (f (k+1)) ≤ isum b (f k) := fun z => bad ⟨k,by omega,by omega,z⟩
        rw [Int.natCast_succ]
        omega
    have g' := grow (b+1) (by omega)
    rw [Int.natCast_succ] at g'
    have := range_sum (s := f (b+1)) (fun _ => h _) b
    omega
  obtain ⟨j,a,c,g⟩ := stable
  have lo := Int.mul_nonneg a (Int.le_of_lt pd)
  have hi := Int.mul_le_mul_of_nonneg_right c (Int.le_of_lt pd)
  have D' : (B+1)*D=B*D+D := by rw [Int.add_mul,Int.one_mul]
  have comp (i : Int) (u : 0 ≤ i) (v : i < b) : f j i ≤ f (j+1) i := by
    unfold f
    rw [Int.add_mul,Int.one_mul]
    exact le _ _ (by omega) (by omega) (by omega) ⟨V,by omega⟩ (by omega)
  have flat := (mass b comp).2 g
  refine ⟨j*D,lo,by omega,?_⟩
  intro i u v
  have p := Int.emod_nonneg i (show B ≠ 0 by omega)
  have m := Int.emod_lt_of_pos i pb
  have t := Int.emod_add_mul_ediv i B
  have := Int.mul_nonneg (Int.le_of_lt pb) (Int.ediv_nonneg u (Int.le_of_lt pb))
  have eq := flat (i%B) p (by omega)
  unfold f at eq
  rw [Int.add_mul,Int.one_mul] at eq
  have a₁ := le (j*D+i%B) (j*D+i) (by omega) (by omega) (by omega)
    ⟨i/B,by omega⟩ (by omega)
  have a₂ := le (j*D+i) (j*D+D+i%B) (by omega) (by omega) (by omega)
    ⟨V-i/B,by rw [Int.mul_sub]; omega⟩ (by omega)
  omega

private theorem travel {L B D : Int} {b : Nat} {s : Int → Int} {c : Int → Nat}
    (hl : 11 ≤ L) (hw : B=L*L-L-8) (ho : L%2=1) (hb : B=b)
    (hd : D=B*(L+2*B+3)) (pb : L ≤ B)
    (range : ∀ x, 1 ≤ s x ∧ s x ≤ 2) (per : ∀ x, s (x+B) = s x)
    (jump : ∀ x, 0 ≤ x → x < D → c (x+L+s x*B)=c x) :
    ∃ R, L+2*B ≤ R ∧ R+(L+2*B) ≤ D ∧ (∃ m, R=m*B) ∧
      ∀ x, 0 ≤ x → x < L+2*B → c (x+R)=c x := by
  let S (x : Int) (k : Nat) := isum k (fun i => s (x+i*L))
  have cyclic (x : Int) : S (x+B) b = S x b := by
    unfold S
    congr 1
    funext i
    rw [show x+B+i*L=x+i*L+B by omega,per]
  have sl (x : Int) (k : Nat) : S (x+L) k-S x k=s (x+k*L)-s x := by
    induction k with
    | zero => simp [S,isum]
    | succ k ih =>
      unfold S at *
      rw [isum, isum, Int.natCast_succ, Int.add_mul, Int.one_mul,
          show x+(k*L+L)=x+L+k*L by omega]
      omega
  have shift (x j : Int) : s (x+j*B) = s x := by
    simpa using repeat_shift (b := B) (a := 0) (f := s) (by simpa using per) x j
  have eq := constant (f := fun x => S x b) hw ho cyclic (by
    intro i
    have g := sl i b
    rw [← hb,Int.mul_comm B L,shift] at g
    omega)
  have bound (x : Int) (k : Nat) : k ≤ S x k ∧ S x k ≤ 2*k :=
    range_sum (fun i => range (x+i*L)) k
  have length (x : Int) (k : Nat) (hk : k ≤ b) :
      0 ≤ k*L+S x k*B ∧ k*L+S x k*B ≤ B*(L+2*B) := by
    have t := bound x k
    have := Int.mul_nonneg (show 0 ≤ (k:Int) by omega) (show 0 ≤ L by omega)
    have := Int.mul_nonneg (show 0 ≤ S x k by omega) (show 0 ≤ B by omega)
    have := Int.mul_le_mul_of_nonneg_right (show (k:Int) ≤ B by omega) (show 0 ≤ L by omega)
    have z := Int.mul_le_mul_of_nonneg_right (show S x k ≤ 2*B by omega) (show 0 ≤ B by omega)
    rw [Int.mul_add,Int.mul_comm B (2*B)]
    omega
  have r := length 0 b (by omega)
  rw [Int.mul_add B (L+2*B),Int.mul_comm B 3] at hd
  have := bound 0 b
  have v := Int.mul_le_mul_of_nonneg_right (show 3 ≤ (b:Int) by omega) (show 0 ≤ L by omega)
  have w := Int.mul_le_mul_of_nonneg_right (show 2 ≤ S 0 b by omega) (show 0 ≤ B by omega)
  refine ⟨b*L+S 0 b*B,by omega,by omega,⟨L+S 0 b,by grind⟩,?_⟩
  intro x a t
  have walk (k : Nat) (hk : k ≤ b) : c (x+(k*L+S x k*B)) = c x := by
    induction k with
    | zero => simp [S,isum]
    | succ k ih =>
      have z := length x k (by omega)
      have g := jump (x+(k*L+S x k*B)) (by omega) (by omega)
      rw [show x+(k*L+S x k*B)=x+k*L+S x k*B by omega,shift] at g
      have h : S x (k+1)=S x k+s (x+k*L) := rfl
      rw [h,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_mul]
      rw [show x+(k*L+L+(S x k*B+s (x+k*L)*B))=x+k*L+S x k*B+L+s (x+k*L)*B by omega,g,
         show x+k*L+S x k*B=x+(k*L+S x k*B) by omega]
      exact ih (by omega)
  rw [← eq x]
  exact walk b (by omega)

private theorem fold {L n : Nat} {B D : Int} {s : Int → Int} {c : Int → Nat}
    (hl : 11 ≤ L) (ho : L%2=1) (he : n+8=L*L)
    (hb : B=(n:Int)-L) (hd : D=B*(L+2*B+3))
    (hc : Proper L n (L+3) c)
    (range : ∀ x, s x = 1 ∨ s x = 2) (per : ∀ x, s (x+B) = s x)
    (jump : ∀ x, 0 ≤ x → x < D → c (x+L+s x*B)=c x) : False := by
  have := Nat.mul_le_mul_right L hl
  have hw : B=(L:Int)*L-L-8 := by rw [← Int.natCast_mul]; omega
  obtain ⟨R,u,v,⟨m,r⟩,move⟩ := travel (b := B.toNat) (by omega) hw (by omega)
    (by omega) hd (by omega) (fun i => by have := range i; omega) per jump
  have pos : 0 < R := by omega
  let f := fun x => c (x%R)
  have ext (x d : Int) (a : 0 ≤ d) (b : d ≤ L+2*B) :
      f (x+d) = c (x%R+d) := by
    have lo := Int.emod_nonneg x (show R ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos x pos
    unfold f
    rw [← Int.emod_add_emod x R d]
    by_cases h : x%R+d < R
    · rw [Int.emod_eq_of_lt (by omega) h]
    rw [← Int.sub_emod_right (x%R+d) R,Int.emod_eq_of_lt (by omega) (by omega)]
    have := move (x%R+d-R) (by omega) (by omega)
    rw [Int.sub_add_cancel] at this
    exact this.symm
  apply endpoint hl ho he (c := f) ⟨fun _ => hc.1 _,by
    intro x d ban
    rw [ext x d (by omega) (by unfold Ban at ban; omega)]
    exact hc.2 _ d ban⟩
  have j (x : Int) : f (x+L+s x*B) = f x := by
    have a := range x
    have e : s x = s (x%R) := by
      have w := repeat_shift (b := B) (a := 0) (f := s)
        (by simpa using per) (x%R) ((x/R)*m)
      rw [show x%R+x/R*m*B=x by
        rw [Int.mul_assoc,r.symm,Int.mul_comm (x/R)]
        exact Int.emod_add_mul_ediv x R,Int.mul_zero,Int.add_zero] at w
      exact w
    have z : s x*B=B ∨ s x*B=2*B := by rcases a with a|a <;> rw [a] <;> omega
    rw [Int.add_assoc,ext _ _ (by omega) (by omega),← Int.add_assoc,e]
    exact jump _ (Int.emod_nonneg _ (by omega)) (by have := Int.emod_lt_of_pos x pos; omega)
  intro x
  constructor
  · have g := j x
    rcases range x with h|h
    · rw [h,show x+L+1*B=x+n by omega] at g
      exact .inl g.symm
    rw [h,show x+L+2*B=x+2*n-L by omega] at g
    exact .inr g.symm
  · rcases range (x-n) with h|h
    · have g := j (x-n)
      rw [h,show x-n+L+1*B=x by omega] at g
      exact .inl g
    have e := per (x-2*n+L)
    rw [show x-2*n+L+B=x-n by omega] at e
    have g := j (x-2*n+L)
    rw [← e,h,show x-2*n+L+L+2*B=x by omega] at g
    exact .inr g

/-- Block length for a one-sided matching failure. -/
def radius (L n : Nat) : Nat := (n-L+1)*((n-L)*(2*n-L+3))

theorem forward {L n : Nat} (hl : 11 ≤ L) (ho : L%2=1) (he : n+8=L*L)
    {c : Int → Nat} (hc : Proper L n (L+3) c) (t : Int) :
    ∃ x, t ≤ x ∧ x < t+radius L n ∧ c x ≠ c (x+n) ∧ c x ≠ c (x+2*n-L) := by
  let B : Int := (n:Int)-L
  let D : Int := B*(L+2*B+3)
  have := Nat.mul_le_mul_right L hl
  have hB : B=(n:Int)-L := rfl
  have hD : D=B*(L+2*B+3) := rfl
  have pd : 0 < D := Int.mul_pos (by omega) (by omega)
  have eq : (radius L n : Int) = (B+1)*D := by
    unfold radius
    simp only [Int.natCast_mul,Int.natCast_add,Int.ofNat_sub (show L ≤ n by omega),
      Int.ofNat_sub (show L ≤ 2*n by omega),Int.cast_ofNat_Int]
    rw [show 2*(n:Int)-L+3=L+2*B+3 by omega]
  apply Classical.byContradiction
  intro bad
  let s := fun i => if c (t+i)=c (t+i+n) then (1:Int) else 2
  have alt (i : Int) : s i = 1 ∨ s i = 2 := by unfold s; split <;> omega
  have go (i : Int) (a : 0 ≤ i) (b : i < (B+1)*D) :
      c (t+i+L+s i*B) = c (t+i) := by
    unfold s
    split
    · rw [show t+i+L+1*B=t+i+n by omega]
      exact Eq.symm (by assumption)
    · rw [show t+i+L+2*B=t+i+2*n-L by omega]
      apply Eq.symm
      exact Classical.byContradiction (fun e => bad ⟨t+i,by omega,by omega,by assumption,e⟩)
  have mono (i : Int) (a : 0 ≤ i) (b : i < (B+1)*D) : s i ≤ s (i+B) := by
    have z := go i a b
    have d := hc.2 (t+i) (n-L) (by unfold Ban; omega)
    rw [show t+i+((n-L:Nat):Int)=t+(i+B) by omega] at d
    by_cases e : s i = 1
    · have := alt (i+B)
      omega
    have e' : s i = 2 := by have := alt i; omega
    rw [e',show t+i+L+2*B=t+(i+B)+n by omega] at z
    have u : c (t+(i+B)) ≠ c (t+(i+B)+n) := by rw [z]; exact d.symm
    rw [e']
    unfold s
    rw [ite_eq_right u]
    omega
  obtain ⟨z,a,b,flat⟩ := plateau (b := B.toNat) (by omega) (by omega) pd
    hD (fun i => by have := alt i; omega) mono
  apply fold hl ho he hB hD (c := fun i => c (t+z+i)) (s := fun i => s (z+i%B))
  · refine ⟨fun _ => hc.1 _,?_⟩
    intro x d hd
    dsimp only
    rw [← Int.add_assoc]
    exact hc.2 _ d hd
  · exact fun _ => alt _
  · intro x; rw [Int.add_emod_right]
  · intro x hx hx'
    rw [← flat x hx hx',show t+z+(x+L+s (z+x)*B)=t+(z+x)+L+s (z+x)*B by omega,
        show t+z+x=t+(z+x) by omega]
    exact go _ (by omega) (by omega)

theorem backward {L n : Nat} (hl : 11 ≤ L) (ho : L%2=1) (he : n+8=L*L)
    {c : Int → Nat} (hc : Proper L n (L+3) c) (t : Int) :
    ∃ x, t ≤ x ∧ x < t+radius L n ∧ c x ≠ c (x-n) ∧ c x ≠ c (x-2*n+L) := by
  have hr : Proper L n (L+3) (fun i => c (-i)) := by
    refine ⟨fun _ => hc.1 _,?_⟩
    intro x d hd
    have h := hc.2 (-(x+d)) d hd
    rw [show -(x+d)+(d:Int) = -x by omega] at h
    exact h.symm
  obtain ⟨x,a,b,u,v⟩ := forward hl ho he hr (-t-radius L n+1)
  rw [show -(x+n) = -x-n by omega] at u
  rw [show -(x+2*n-L)= -x-2*n+L by omega] at v
  exact ⟨-x,by omega,by omega,u,v⟩

end Spike.Orbit
