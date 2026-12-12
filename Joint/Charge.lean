import Joint.Transfer
import Solution.Sums
import Solution.Density
import Spike.SquareFold

namespace Spike.Gap

/-- Scaled by ten. Large excess may pay half to either side.
    A small excess pays only for a tight span with a moderate other neighbour. -/
def give (L x r w : Int) : Int :=
  if L-4 ≤ x then
    if L+1 ≤ x ∧ x ≤ L+2 then
      if r = -L-1 ∧ w < L-4 then 5*(L+3)+L-3 else 5*(2*x-L-3)+L-3
    else 5*x+L-3
  else if 0 ≤ x ∧ r = -L-1 ∧ w < 2*L then 2*(5*x+L-3) else 0

private theorem nonneg {L : Int} (hl : 13 ≤ L) (x r w : Int) :
    0 ≤ give L x r w := by
  unfold give
  repeat' first | omega | split

private theorem large {L a x : Int} (hl : 13 ≤ L) (r w : Int)
    (hx : 0 ≤ a → a*L ≤ x) :
    5*(a*L) ≤ give L x r w ∧ (1 ≤ a → 5*(a*L)+L-8 ≤ give L x r w) := by
  have := nonneg hl x r w
  by_cases h : 1 ≤ a
  · have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ L by omega)
    rw [Int.one_mul] at this
    have := hx (by omega)
    have dich : a*L = L ∨ 2*L ≤ a*L := by
      by_cases s : 2 ≤ a
      · exact .inr (Int.mul_le_mul_of_nonneg_right s (by omega))
      rw [show a = 1 by omega, Int.one_mul]
      exact .inl rfl
    rw [give,ite_eq_left (by omega)]
    repeat' first | omega | split
  have := Int.mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega)
    (show 0 ≤ L by omega)
  omega

private theorem loose {L a b u v s X Y : Int} (hl : 13 ≤ L)
    (hs : 1 ≤ s) (hu : u*L ≤ s) (hv : v*L ≤ s)
    (h : s+1 ≤ a+b+u+v)
    (hx : 5*(a*L) ≤ X ∧ (1 ≤ a → 5*(a*L)+L-8 ≤ X))
    (hy : 5*(b*L) ≤ Y ∧ (1 ≤ b → 5*(b*L)+L-8 ≤ Y)) :
    10*(L+1+s) < 2*(L-3)+X+Y := by
  have e := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ L by omega)
  simp only [Int.add_mul,Int.one_mul] at e
  by_cases h1 : s = 1
  · have mu : u ≤ 0 := by
      by_cases hu' : 1 ≤ u
      · have := Int.mul_le_mul_of_nonneg_right hu' (show 0 ≤ L by omega)
        rw [Int.one_mul] at this
        omega
      omega
    have mv : v ≤ 0 := by
      by_cases hv' : 1 ≤ v
      · have := Int.mul_le_mul_of_nonneg_right hv' (show 0 ≤ L by omega)
        rw [Int.one_mul] at this
        omega
      omega
    have p := Int.mul_le_mul_of_nonneg_right (show 2 ≤ a+b by omega)
      (show 0 ≤ L by omega)
    rw [Int.add_mul] at p
    omega
  have p := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ s-1 by omega)
  rw [Int.sub_mul s 1 L,Int.one_mul] at p
  omega

private theorem tight_charge {L a b x y : Int} (hl : 13 ≤ L) (h : 1 ≤ a+b)
    (hx : 0 ≤ a → a*L+1 ≤ x) (hy : 0 ≤ b → b*L+1 ≤ y) :
    let R := 2*(L-3)+give L x (-L-1) y+give L y (-L-1) x
    10*(L+1) ≤ R ∧ (R ≤ 10*(L+1) →
      (x = 1 ∧ L+1 ≤ y ∧ y ≤ L+3) ∨ (y = 1 ∧ L+1 ≤ x ∧ x ≤ L+3)) := by
  dsimp only
  have nx := nonneg hl x (-L-1) y
  have ny := nonneg hl y (-L-1) x
  by_cases bx : 2*L ≤ x
  · rw [give,ite_eq_left (by omega)]
    repeat' first | omega | split
  by_cases by' : 2*L ≤ y
  · rw [give.eq_def L y,ite_eq_left (by omega),ite_eq_right (by omega)]
    omega
  have aux (r z : Int) (hz : z < 2*L) (hh : 0 ≤ r → r*L+1 ≤ z) :
      r ≤ 1 ∧ (r = 0 → 1 ≤ z) ∧ (r = 1 → L+1 ≤ z) := by
    by_cases b : 2 ≤ r
    · have := Int.mul_le_mul_of_nonneg_right b (show 0 ≤ L by omega)
      have := hh (by omega)
      omega
    refine ⟨by omega,?_,?_⟩
    · rintro rfl
      simpa using hh (by omega)
    · rintro rfl
      simpa using hh (by omega)
  have := aux a x (by omega) hx
  have := aux b y (by omega) hy
  unfold give
  repeat' first | omega | split

variable {L q : Int} {y z p t : Int → Int}

private theorem receive (M : Model L q y z p t) (hl : 13 ≤ L) (i : Int) (h : t i < 0) :
    let R := 10*t i + 2*(L-3) + give L (t (i-q)) (t i) (t (i+q)) +
      give L (t (i+q)) (t i) (t (i-q))
    0 ≤ R ∧ (R ≤ 0 → t i = -L-1 ∧
      ((t (i-q) = 1 ∧ L+1 ≤ t (i+q) ∧ t (i+q) ≤ L+3) ∨
       (t (i+q) = 1 ∧ L+1 ≤ t (i-q) ∧ t (i-q) ≤ L+3))) := by
  dsimp only
  have w := M.width
  have u := M.mono i (i+q) (by omega)
  have e := M.identity i
  have a := M.low i h
  by_cases he : t i = -L-1
  · have := M.tight he
    have := tight_charge (a := -z i) (b := -y (i+q)) (x := t (i-q)) (y := t (i+q))
      hl (by omega) (fun l => M.right i he (by omega)) (fun l => M.left i he (by omega))
    dsimp only at this
    rw [he]
    omega
  have x := large (a := -z i) (x := t (i-q)) hl (t i) (t (i+q)) (by
    intro l
    by_cases hh : t (i-q) < 0
    · have := M.low _ hh
      rw [Int.sub_add_cancel] at this
      omega
    have := M.high (i-q) (by omega)
    rw [Int.sub_add_cancel] at this
    omega)
  have y' := large (a := -y (i+q)) (x := t (i+q)) hl (t i) (t (i-q)) (by
    intro l
    by_cases hh : t (i+q) < 0
    · have := M.low _ hh
      omega
    exact (M.high (i+q) (by omega)).2.2.1)
  have := loose (s := -t i - L - 1) hl (by omega) a.2.2.2.1 a.2.2.2.2
    (by omega) x y'
  omega

def west (L q : Int) (t : Int → Int) (i : Int) : Int :=
  give L (t i) (t (i-q)) (t (i-q-q))
def east (L q : Int) (t : Int → Int) (i : Int) : Int :=
  give L (t i) (t (i+q)) (t (i+q+q))

private theorem spend (M : Model L q y z p t) (hl : 13 ≤ L) (i : Int) (h : 0 ≤ t i) :
    west L q t i + east L q t i ≤ 10*t i + 2*(L-3) := by
  unfold west east
  have := nonneg hl (t (i-q)) (t i) (t (i+q))
  have := nonneg hl (t (i+q)) (t i) (t (i-q))
  have ns := M.no_sharing i (by omega)
  have ns' : L+1 ≤ t i → t i ≤ L+2 → t (i-q) = -L-1 → t (i+q) = -L-1 →
      t (i-q-q) < L-4 → t (i+q+q) < L-4 → False := by
    intro l u a b c d
    have hh (j : Int) (he : t j < L-4) : 0 ≤ y j ∧ 0 ≤ z (j+q) := by
      by_cases e : t j < 0
      · have := M.low _ e
        omega
      have := M.small (i := j) (by omega) (by omega)
      omega
    have aa := hh _ c
    have bb := hh _ d
    have wa := M.width
    have := M.mono (i-q) i (by omega)
    have := M.mono (i+q) (i+q+q) (by omega)
    have ia := M.identity (i-q)
    have ib := M.identity (i+q)
    have ta := M.tight a
    have tb := M.tight b
    have m := M.moderate (i := i) (by omega)
    rw [Int.sub_add_cancel] at aa ia ta
    have := M.strong i a b (by omega) (by omega)
    omega
  suffices give L (t i) (t (i-q)) (t (i-q-q)) + give L (t i) (t (i+q)) (t (i+q+q)) ≤
      10*t i + 2*(L-3) by omega
  unfold give
  repeat' first | omega | split
  all_goals first
    | exact False.elim (ns (by omega) (by omega) (by omega) (by omega) (by omega))
    | exact False.elim (ns' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

def cost (L q : Int) (t : Int → Int) (i : Int) : Int :=
  10*t i + 2*(L-3) + east L q t (i-q) + west L q t (i+q) -
    (west L q t i + east L q t i)

theorem balance (M : Model L q y z p t) (hl : 13 ≤ L) (i : Int) : 0 ≤ cost L q t i := by
  unfold cost
  by_cases h : t i < 0
  · have r := (receive M hl i h).1
    have e (a b : Int) : give L (t i) a b = 0 := by
      rw [give,ite_eq_right (by omega),ite_eq_right (by omega)]
    unfold west east
    rw [Int.sub_add_cancel,Int.add_sub_cancel,e,e]
    omega
  have := spend M hl i (by omega)
  have := nonneg hl (t (i-q)) (t ((i-q)+q)) (t ((i-q)+q+q))
  have := nonneg hl (t (i+q)) (t ((i+q)-q)) (t ((i+q)-q-q))
  unfold west east at *
  omega

private theorem flat_short (M : Model L q y z p t) (hl : 13 ≤ L) {i : Int}
    (hi : cost L q t i ≤ 0) (h : t i < 0) :
    t i = -L-1 ∧
      ((t (i-q) = 1 ∧ L+1 ≤ t (i+q) ∧ t (i+q) ≤ L+3) ∨
       (t (i+q) = 1 ∧ L+1 ≤ t (i-q) ∧ t (i-q) ≤ L+3)) := by
  have e (a b : Int) : give L (t i) a b = 0 := by
    rw [give,ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold cost west east at hi
  rw [Int.sub_add_cancel,Int.add_sub_cancel,e,e] at hi
  exact (receive M hl i h).2 (by omega)

private theorem flat_long (M : Model L q y z p t) (hl : 13 ≤ L) {i : Int}
    (hi : cost L q t i ≤ 0) (h : 0 ≤ t i) :
    t (i-q) < L-4 ∧ t (i+q) < L-4 ∧
      (t i < L-4 → t (i-q) < 0 ∨ t (i+q) < 0) := by
  have lemma1 (x a b : Int) (e : give L x a b ≤ 0) : x < L-4 := by
    unfold give at e
    split at e
    · split at e
      · split at e <;> omega
      omega
    omega
  have sp := spend M hl i h
  unfold cost west east at hi
  unfold west east at sp
  rw [Int.sub_add_cancel,Int.add_sub_cancel] at hi
  have := nonneg hl (t (i-q)) (t i) (t (i+q))
  have := nonneg hl (t (i+q)) (t i) (t (i-q))
  refine ⟨lemma1 _ (t i) (t (i+q)) (by omega),lemma1 _ (t i) (t (i-q)) (by omega),?_⟩
  intro u
  by_cases b : t (i-q) < 0 ∨ t (i+q) < 0
  · exact b
  have e (a w : Int) (ha : 0 ≤ a) : give L (t i) a w = 0 := by
    rw [give,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [e _ _ (by omega),e _ _ (by omega)] at hi
  omega

private theorem push (M : Model L q y z p t) (hl : 13 ≤ L) {i : Int}
    (h : L-4 ≤ t i) (l : cost L q t (i-q) ≤ 0) (r : cost L q t (i+q) ≤ 0) :
    t (i+q) < 0 ∧ L-4 ≤ t (i+1) := by
  have ls : t (i-q) < 0 := by
    by_cases e : 0 ≤ t (i-q)
    · have := flat_long M hl l e
      rw [Int.sub_add_cancel] at this
      omega
    omega
  have rs : t (i+q) < 0 := by
    by_cases e : 0 ≤ t (i+q)
    · have := flat_long M hl r e
      rw [Int.add_sub_cancel] at this
      omega
    omega
  have a := flat_short M hl l ls
  have b := flat_short M hl r rs
  have lt := M.tight a.1
  have rt := M.tight b.1
  have ia := M.identity (i-q)
  have ib := M.identity (i+q)
  rw [Int.sub_add_cancel] at a lt ia
  rw [Int.add_sub_cancel] at b
  have u := (M.small (i := i-q-q) (by omega) (by omega)).2
  rw [Int.sub_add_cancel] at u
  have v := (M.small (i := i+q+q) (by omega) (by omega)).1
  have w := M.width
  have := M.mono (i-q) i (by omega)
  have := M.mono (i+q) (i+q+q) (by omega)
  have := M.moderate (i := i) (by omega)
  have e := M.strong i a.1 b.1 (by omega) (by omega)
  have ey := e.2 (by omega)
  by_cases c : t (i+1) < 0
  · have := (M.low _ c).1
    omega
  by_cases f : t (i+1) < L
  · have := M.small (by omega) f
    omega
  omega

/-- A strictly positive net cost occurs in every 7q+1 indices. -/
theorem positive (M : Model L q y z p t) (hl : 13 ≤ L) (a : Int) :
    ∃ i, a ≤ i ∧ i ≤ a+7*q ∧ 0 < cost L q t i := by
  have w := M.width
  apply Classical.byContradiction
  intro bad
  have flat (i : Int) (u : a ≤ i) (v : i ≤ a+7*q) : cost L q t i ≤ 0 :=
    Int.le_of_not_gt (fun e => bad ⟨i,u,v,e⟩)
  have seed : ∃ j, a+q ≤ j ∧ j ≤ a+5*q ∧ L-4 ≤ t j := by
    let k := a+3*q
    have eq : k = a+3*q := rfl
    by_cases e : L-4 ≤ t k
    · exact ⟨k,by omega,by omega,e⟩
    have ex : ∃ b, k-q ≤ b ∧ b ≤ k+q ∧ t b < 0 := by
      by_cases v : t k < 0
      · exact ⟨k,by omega,by omega,v⟩
      rcases (flat_long M hl (flat k (by omega) (by omega)) (by omega)).2.2
        (by omega) with u|u
      · exact ⟨k-q,by omega,by omega,u⟩
      · exact ⟨k+q,by omega,by omega,u⟩
    obtain ⟨b,b₁,b₂,b₃⟩ := ex
    rcases (flat_short M hl (flat b (by omega) (by omega)) b₃).2 with h|h
    · exact ⟨b+q,by omega,by omega,by omega⟩
    · exact ⟨b-q,by omega,by omega,by omega⟩
  obtain ⟨j,u,v,h⟩ := seed
  have grow (k : Nat) (hk : (k : Int) ≤ q) : L-4 ≤ t (j+k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Int.natCast_succ,← Int.add_assoc]
      exact (push M hl (ih (by omega)) (flat _ (by omega) (by omega))
        (flat _ (by omega) (by omega))).2
  have e := grow q.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at e
  have := (push M hl h (flat _ (by omega) (by omega)) (flat _ (by omega) (by omega))).1
  omega

private theorem slide (f : Int → Int) (a : Int) (q : Nat) :
    isum q (fun j => f (a+1+j)) - isum q (fun j => f (a+j)) = f (a+q)-f a := by
  induction q with
  | zero => simp [isum]
  | succ q ih =>
    rw [isum,isum,Int.natCast_succ,show a+1+(q : Int) = a+(q+1) by omega]
    omega

private theorem advance {f : Int → Int} {N : Nat} {T : Int}
    (h : ∀ i, f (i+N) = f i+T) (a : Int) (q : Nat) :
    isum q (fun j => f (a+N+j)) - isum q (fun j => f (a+j)) = q*T := by
  induction q with
  | zero => simp [isum]
  | succ q ih =>
    rw [isum,isum,Int.natCast_succ,Int.add_mul,Int.one_mul,
        show a+(N : Int)+q=a+q+N by omega,h]
    omega

private theorem slope (F : Int → Int) (P : Int) (s : ∀ i, P ≤ F (i+1)-F i) (N : Nat) :
    P*N ≤ F N - F 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have := s n
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

private theorem improved {N D : Nat} {P R : Int} {F : Int → Int}
    (h : ∀ i, P ≤ F (i+1)-F i)
    (g : ∀ i : Int, ∃ j : Int, i ≤ j ∧ j < i+D ∧ P < F (j+1)-F j)
    (hp : ∀ i, F (i+N) = F i + R) :
    (D*P+1)*N ≤ D*R := by
  have span (a b : Int) (hab : a ≤ b) : P*(b-a) ≤ F b-F a := by
    have u := slope (fun i => F (a+i)) P (fun i => by
      rw [← Int.add_assoc]
      exact h _) (b-a).toNat
    rwa [Int.toNat_of_nonneg (by omega),show a+(b-a)=b by omega,Int.add_zero] at u
  let G := fun i => isum D (fun j => F (i+j))
  have rise (i : Int) : D*P+1 ≤ G (i+1)-G i := by
    obtain ⟨j,hj,hj',e⟩ := g i
    have a := span i j hj
    have b := span (j+1) (i+D) (by omega)
    rw [Int.mul_sub] at a
    rw [Int.mul_sub,Int.mul_add,Int.mul_add,Int.mul_one] at b
    unfold G
    rw [slide,Int.mul_comm _ P]
    omega
  have s := slope _ _ rise N
  have u := advance hp 0 D
  rw [Int.zero_add] at u
  unfold G at s
  omega

/-- Summed cost of the directional transfers on a periodic row. -/
theorem periodic {N T L n q : Nat} {x : Int → Int} (r : Row L n x)
    (hl : 13 ≤ L) (hq : 1 ≤ q) (hw : q+3 ≤ L) (he : n+2 = q*(L+2)+L)
    (hp : ∀ i : Int, x (i+N) = x i + T) :
    ((7*q+1)*(2*(5*n+3-L))+1)*N ≤ ((7*q+1)*(10*q))*T := by
  let t := fun i => x (i+q) - x i - n
  obtain ⟨y,z,p,M⟩ := model r (by omega) hq hw he
  let W := west L q t
  let E := east L q t
  let F (i : Int) := 10 * isum q (fun j => x (i+j)) + isum q (fun j => W (i+j)) -
    isum q (fun j => E (i-q+j))
  have bound (i : Int) : 2*(5*(n : Int)+3-L) + cost L q t i = F (i+1)-F i := by
    change 2*(5*(n : Int)+3-L) + (10*t i + 2*((L : Int)-3) + E (i-q) + W (i+q) - (W i + E i)) = _
    have b := slide x i q
    have c := slide W i q
    have d := slide E (i-q) q
    rw [Int.sub_add_cancel] at d
    unfold F
    rw [show i+1-(q : Int)=i-q+1 by omega]
    unfold t
    omega
  have per (i : Int) : t (i+N) = t i := by
    unfold t
    rw [show i+(N : Int)+q=i+q+N by omega,hp,hp]
    omega
  have wp (i : Int) : W (i+N) = W i + 0 := by
    unfold W west
    rw [show i+(N : Int)-q=i-q+N by omega,show i-(q : Int)+N-q=i-q-q+N by omega,
      per,per,per, Int.add_zero]
  have ep (i : Int) : E (i+N) = E i + 0 := by
    unfold E east
    rw [show i+(N : Int)+q=i+q+N by omega,show i+(q : Int)+N+q=i+q+q+N by omega,
      per,per,per, Int.add_zero]
  have shift (i : Int) : F (i+N) = F i + (10*(q : Int))*T := by
    have b := advance hp i q
    have c := advance wp i q
    have d := advance ep (i-q) q
    rw [show i-(q : Int)+N=i+N-q by omega,Int.mul_zero] at d
    rw [Int.mul_zero] at c
    unfold F
    rw [Int.mul_assoc]
    omega
  have hn := r.pos
  have out := improved (D := 7*q+1) (P := 2*(5*(n : Int)+3-L)) (by
      intro i
      rw [← bound]
      have h : 0 ≤ cost L q t i := balance M (by omega) i
      omega) (by
      intro i
      obtain ⟨j,a,b,h⟩ := positive M (by omega) i
      refine ⟨j,a,by omega,?_⟩
      rw [← bound]
      change 0 < cost L q t j at h
      omega) shift
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub (show L ≤ 5*n+3 by omega),
    Int.cast_ofNat_Int]
  rw [Int.mul_assoc _ (10*(q : Int))]
  simpa only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int,Int.natCast_one] using out

/-- Arbitrary multiple assignments, without any period hypothesis. -/
theorem lower {L n q b k : Nat} (hl : 13 ≤ L) (hq : 1 ≤ q) (hw : q+3 ≤ L)
    (he : n+2 = q*(L+2)+L) (hc : Multi L n b k) :
    ((7*q+1)*(2*(5*n+3-L))+1)*b ≤ k*((7*q+1)*(10*q)) := by
  have u := Nat.mul_le_mul_right (L+2) hq
  rw [Nat.one_mul] at u
  apply density_transfer (by omega) hc
  intro N T x _ hp hs
  exact periodic ⟨by omega,by omega,hs⟩ hl hq hw he hp

theorem square_lower {m a q b k : Nat} (hm : 6 ≤ m) (ha : m < a) (hq : 1 ≤ q)
    (hw : q+3 ≤ 2*m+1) (he : a+m+1+2 = q*(2*m+3)+(2*m+1))
    (hc : SquareMulti m a b k) :
    ((7*q+1)*(2*(5*(a+m+1)+3-(2*m+1)))+1)*b ≤ k*((7*q+1)*(10*q)) :=
  lower (by omega) hq hw he ((fold_bridge (by omega) ha).mp hc)

end Spike.Gap
