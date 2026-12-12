import Spike.Graph
import Spike.Windows
import Joint.Double

namespace Spike

/-- In the move from the clique at t to the clique at t+1, match the
    outgoing left and central colors, and the incoming right and central
    colors. The remaining outside pair is unrestricted. -/
def IdealStep (L n : Nat) (c : Int → Nat) (t : Int) : Prop :=
  (c (t+L-n) = c (t+L) ∨ c (t+L-n) = c (t+n)) ∧
  (c (t+n) = c (t+L-n) ∨ c (t+n) = c t) ∧
  (c t = c (t+L-n+1) ∨ c t = c (t+L) ∨ c t = c (t+n)) ∧
  (c (t+L) = c (t+L-n) ∨ c (t+L) = c t ∨ c (t+L) = c (t+n-1))

namespace Ideal

variable {L n : Nat} {c : Int → Nat}

private def free (L n : Nat) (c : Int → Nat) (t : Int) (v : Nat) : Prop :=
  v ≠ c (t+L-n) ∧ v ≠ c (t+n-1) ∧ ∀ x, t ≤ x → x < t+L → v ≠ c x

private theorem sep (hn : L < n) (hc : Proper L n (L+3) c) {x y : Int}
    (h : (0 < y-x ∧ y-x < L) ∨ (n ≤ y-x+L ∧ y-x < n) ∨ y-x+L+1 = 2*n) :
    c x ≠ c y := by
  have z := hc.2 x (y-x).toNat (by unfold Ban; omega)
  rwa [show x + ((y-x).toNat : Int) = y by omega] at z

/- A clique omits at most one color in the specified palette. -/
private theorem unique (hn : L < n) (hc : Proper L n (L+3) c) {t : Int} {u v : Nat}
    (hu : u < L+3) (hv : v < L+3) (fu : free L n c t u) (fv : free L n c t v) : u = v := by
  let mid := (List.range L).map (fun i : Nat => c (t+i))
  have mid_mem {z : Nat} (hz : z ∈ mid) : ∃ x, t ≤ x ∧ x < t+L ∧ z = c x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have := List.mem_range.mp hi
    exact ⟨t+i, by omega, by omega, rfl⟩
  have md : mid.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj hij
    have := List.mem_range.mp hj
    exact sep hn hc (by omega)
  let all := c (t+L-n) :: c (t+n-1) :: mid
  have outside {z : Nat} (hz : free L n c t z) : z ∉ all := by
    intro h
    simp only [all,List.mem_cons] at h
    rcases h with h|h|h
    · exact hz.1 h
    · exact hz.2.1 h
    · obtain ⟨x,hx,hx',e⟩ := mid_mem h
      exact hz.2.2 x hx hx' e
  have ad : all.Nodup := by
    simp only [all, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨sep hn hc (by omega), ?_⟩, ?_, md⟩
    · intro h
      obtain ⟨x,hx,hx',e⟩ := mid_mem h
      exact sep hn hc (by omega) e
    · intro h
      obtain ⟨x,hx,hx',e⟩ := mid_mem h
      exact sep hn hc (by omega) e.symm
  by_cases h : u = v
  · exact h
  have ud : (u :: v :: all).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨h, outside fu⟩, outside fv, ad⟩
  have bound : (u :: v :: all).length ≤ (List.range (L+3)).length := by
    apply ud.length_le_of_subset
    intro z hz
    apply List.mem_range.mpr
    simp only [all, List.mem_cons] at hz
    rcases hz with rfl|rfl|rfl|rfl|hz
    · exact hu
    · exact hv
    · exact hc.1 _
    · exact hc.1 _
    · obtain ⟨x,_,_,rfl⟩ := mid_mem hz
      exact hc.1 x
  simp only [all,mid,List.length_cons,List.length_map,List.length_range] at bound
  omega

/- The old colors are a,b,d. The new colors are e,f,g. -/
private theorem match_step {a b d e f g : Nat} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (ma : a = f ∨ a = g) (mg : g = a ∨ g = b)
    (mb : b = e ∨ b = f ∨ b = g) (mf : f = a ∨ f = b ∨ f = d) :
    (b = g ↔ a = f) ∧ (b ≠ e ↔ d ≠ f) ∧ (b = g → b ≠ e) ∧
    (b ≠ e → d ≠ g ∧ a ≠ e) ∧ (b = e → a = g ∧ d = f) := by
  grind

private def mark (n : Nat) (c : Int → Nat) (t : Int) : Prop := c t = c (t+n)
private def turn (L n : Nat) (c : Int → Nat) (t : Int) : Prop := c t ≠ c (t+L-n+1)

private def change (L n : Nat) (c : Int → Nat) (t : Int) : Prop :=
  turn L n c t ∧ c (t+n-1) ≠ c (t+L-n+1)

private structure Moves (L n : Nat) (c : Int → Nat) : Prop where
  left : ∀ t, mark n c t ↔ mark n c (t+L-n)
  right : ∀ t, turn L n c t ↔ turn L n c (t+n-1)
  force : ∀ t, mark n c t → turn L n c t
  leave : ∀ t, change L n c t → free L n c (t+1) (c (t+n-1))
  enter : ∀ t, change L n c t → free L n c t (c (t+L-n+1))
  stay : ∀ t, ¬change L n c t → ∀ v, free L n c t v → free L n c (t+1) v

private theorem moves (hl : 5 ≤ L) (hn : L < n) (hc : Proper L n (L+3) c)
    (hi : ∀ t, IdealStep L n c t) : Moves L n c := by
  have step (t : Int) := match_step (a := c (t+L-n)) (b := c t) (d := c (t+n-1))
    (e := c (t+L-n+1)) (f := c (t+L)) (g := c (t+n))
    (sep hn hc (by omega)) (sep hn hc (by omega)) (sep hn hc (by omega))
    (sep hn hc (by omega)) (sep hn hc (by omega)) (sep hn hc (by omega))
    (hi t).1 (hi t).2.1 (hi t).2.2.1 (hi t).2.2.2
  constructor
  · intro t
    unfold mark
    rw [show t+L-n+n=t+L by omega]
    exact (step t).1
  · intro t
    unfold turn
    rw [show t+n-1+L-n+1=t+L by omega]
    exact (step t).2.1
  · exact fun t => (step t).2.2.1
  · intro t h
    unfold free
    rw [show t+1+L-n=t+L-n+1 by omega, show t+1+n-1=t+n by omega]
    refine ⟨h.2, ((step t).2.2.2.1 h.1).1, ?_⟩
    intro x hx hx'
    by_cases e : x=t+L
    · subst x
      exact (step t).2.1.mp h.1
    exact (sep hn hc (by omega)).symm
  · intro t h
    refine ⟨((step t).2.2.2.1 h.1).2.symm, h.2.symm, ?_⟩
    intro x hx hx'
    by_cases e : x=t
    · subst x
      exact Ne.symm h.1
    exact sep hn hc (by omega)
  · intro t h v hv
    by_cases neq : turn L n c t
    · have eq : c (t+n-1) = c (t+L-n+1) := Classical.byContradiction (fun ne => h ⟨neq,ne⟩)
      unfold free
      rw [show t+1+L-n=t+L-n+1 by omega, show t+1+n-1=t+n by omega, ← eq]
      have mt := hv.2.2 t (by omega) (by omega)
      have mg := (hi t).2.1
      have mf := (hi t).2.2.2
      obtain ⟨hv1,hv2,hv3⟩ := hv
      refine ⟨hv2,by grind,?_⟩
      intro x hx hx'
      by_cases e : x=t+L
      · subst x; grind
      exact hv3 x (by omega) (by omega)
    have e : c t = c (t+L-n+1) := Classical.byContradiction neq
    obtain ⟨p,q⟩ := (step t).2.2.2.2 e
    unfold free
    rw [show t+1+L-n=t+L-n+1 by omega, show t+1+n-1=t+n by omega, ← e, ← p]
    refine ⟨hv.2.2 t (by omega) (by omega), hv.1, ?_⟩
    intro x hx hx'
    by_cases eq : x=t+L
    · rw [eq, ← q]
      exact hv.2.1
    exact hv.2.2 x (by omega) (by omega)

/- A turn within fewer than L−2 steps forces a mark immediately after
   the current turn. Propagate a missing color from the earlier turn,
   replacing it whenever there is an intervening turn. -/
private theorem recent {u t : Int} (hm : Moves L n c) (hu : change L n c u)
    (hut : u < t) :
    ∃ s, u ≤ s ∧ s < t ∧ free L n c t (c (s+n-1)) := by
  suffices ∀ i : Nat, ∃ s, u ≤ s ∧ s < u+1+i ∧ free L n c (u+1+i) (c (s+n-1)) by
    simpa only [show u+1+((t-u-1).toNat : Int) = t by omega] using this (t-u-1).toNat
  intro i
  induction i with
  | zero => exact ⟨u, by omega, by omega, by simpa using hm.leave u hu⟩
  | succ i ih =>
    rw [Int.natCast_succ, ← Int.add_assoc]
    by_cases h : change L n c (u+1+i)
    · exact ⟨u+1+i, by omega, by omega, hm.leave _ h⟩
    obtain ⟨s,hs,hs',hf⟩ := ih
    exact ⟨s,hs,by omega,hm.stay _ h _ hf⟩

private theorem short_return (hn : L < n) (hc : Proper L n (L+3) c)
    (hi : ∀ t, IdealStep L n c t) (hm : Moves L n c) {t : Int}
    {d : Int} (hd : 0 < d) (hd' : d+3 ≤ L) (ht : change L n c t) (hu : change L n c (t-d)) : mark n c (t+1) := by
  obtain ⟨s,hs,hs',hf⟩ := recent hm hu (show t-d < t by omega)
  have e := unique hn hc (hc.1 _) (hc.1 _) hf (hm.enter _ ht)
  apply (hm.left _).mpr
  unfold mark
  rw [show t+1+L-n=t+L-n+1 by omega,show t+L-n+1+n=t+1+L by omega]
  rcases (hi (t+1)).1 with h|h
  · rwa [show t+1+L-n=t+L-n+1 by omega] at h
  · rw [show t+1+L-n=t+L-n+1 by omega] at h
    exact False.elim (sep hn hc (by omega) (e.trans h))

private theorem slide {p : Int → Prop} {d : Int}
    (h : ∀ t, p t ↔ p (t+d)) (t j : Int) : p t ↔ p (t+j*d) := by
  have pos (x : Int) (k : Nat) : p x ↔ p (x+k*d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc]
      exact ih.trans (h _)
  by_cases hj : 0 ≤ j
  · simpa only [Int.toNat_of_nonneg hj] using pos t j.toNat
  have a := pos (t+j*d) (-j).toNat
  rw [Int.toNat_of_nonneg (by omega), Int.neg_mul,
      show t+j*d+ -(j*d) = t by omega] at a
  exact a.symm

private theorem no_n_cycle {q : Nat} (hl : 5 ≤ L) (hn : L < n) (hw : q+3 ≤ L)
    (he : n+2 = q*(L+2)+L) (hc : Proper L n (L+3) c) (hp : Period n c) : False := by
  have a := period_bound (by omega) hn hc hp
  have b := Nat.mod_add_div n (L+2)
  have b' := Nat.mod_lt n (show 0 < L+2 by omega)
  have h : n/(L+2) ≤ q := by
    apply Nat.le_of_not_gt
    intro h
    have z := Nat.mul_le_mul_left (L+2) (show q+1 ≤ n/(L+2) by omega)
    rw [Nat.mul_succ,Nat.mul_comm _ q] at z
    omega
  have z := Nat.le_trans a (Nat.mul_le_mul_left (L+3) h)
  rw [Nat.mul_comm _ q,show L+3=L+2+1 by omega,Nat.mul_succ q] at z
  omega

/- A mark forces turns on an entire class modulo L-1. -/
private theorem orbit (hm : Moves L n c) {x : Int} (h : mark n c x) (j : Int) :
    turn L n c (x+j*((L:Int)-1)) := by
  have a := (slide (p := mark n c) (d := (L:Int)-n)
    (fun t => by rw [show t+((L:Int)-n)=t+L-n by omega]; exact hm.left t) x j).mp h
  have b := (slide (p := turn L n c) (d := (n:Int)-1)
    (fun t => by rw [show t+((n:Int)-1)=t+n-1 by omega]; exact hm.right t) _ j).mp
    (hm.force _ a)
  rwa [show x+j*((L:Int)-n)+j*((n:Int)-1)=x+j*((L:Int)-1) by grind] at b

/- If the remaining outside colors match, both adjacent sites have
   marks. This allows a turn to occur without a change of hole. -/
private theorem matched (hl : 5 ≤ L) (hn : L < n) (hc : Proper L n (L+3) c)
    (hi : ∀ t, IdealStep L n c t) (hm : Moves L n c) {t : Int}
    (e : c (t+n-1) = c (t+L-n+1)) :
    mark n c (t-1) ∧ mark n c (t+1) := by
  constructor
  · rcases (hi (t-1)).2.1 with h|h
    · rw [show t-1+n=t+n-1 by omega] at h
      exact False.elim (sep hn hc (by omega) (h.symm.trans e))
    · exact h.symm
  · apply (hm.left _).mpr
    unfold mark
    rw [show t+1+L-n+n=t+1+L by omega]
    rcases (hi (t+1)).1 with h|h
    · exact h
    · rw [show t+1+L-n=t+L-n+1 by omega] at h
      exact False.elim (sep hn hc (by omega) (e.trans h))

/- Consecutive turns propagate. If the next site has no mark, every
   preceding turn at distance at most L−3 must be a matched outside
   pair. Iterating this gives a mark exactly L−1 sites before the
   target, which forces a turn at the target itself. -/
private theorem next_turn (hl : 5 ≤ L) (hn : L < n) (hc : Proper L n (L+3) c)
    (hi : ∀ t, IdealStep L n c t) (hm : Moves L n c) {t : Int}
    (a : turn L n c (t-1)) (b : turn L n c t) : turn L n c (t+1) := by
  by_cases p : mark n c (t+1)
  · exact hm.force _ p
  have h : change L n c t := ⟨b, fun e => p (matched hl hn hc hi hm e).2⟩
  have chain (j : Nat) (hj : j+4 ≤ L) : mark n c (t-1-j-1) := by
    have r : turn L n c (t-1-j) := by
      induction j with
      | zero => simpa using a
      | succ j ih =>
        have tt := ih (by omega)
        have e : c (t-1-j+n-1) = c (t-1-j+L-n+1) := by
          apply Classical.byContradiction
          intro ne
          apply p
          exact short_return hn hc hi hm (d := 1+j) (by omega) (by omega) h
            (by rw [show t-(1+j)=t-1-j by omega]; exact ⟨tt,ne⟩)
        rw [show t-1-(j.succ:Int)=t-1-j-1 by omega]
        exact hm.force _ (matched hl hn hc hi hm e).1
    have e : c (t-1-j+n-1) = c (t-1-j+L-n+1) := by
      apply Classical.byContradiction
      intro ne
      apply p
      exact short_return hn hc hi hm (d := 1+j) (by omega) (by omega) h
        (by rw [show t-(1+j)=t-1-j by omega]; exact ⟨r,ne⟩)
    exact (matched hl hn hc hi hm e).1
  have u := orbit hm (chain (L-4) (by omega)) 1
  rwa [Int.one_mul, show t-1-((L-4:Nat):Int)-1+((L:Int)-1)=t+1 by omega] at u

private theorem all_turns (hl : 5 ≤ L) (hn : L < n) (hc : Proper L n (L+3) c)
    (hi : ∀ t, IdealStep L n c t) (hm : Moves L n c) {t : Int}
    (a : turn L n c (t-1)) (b : turn L n c t) : ∀ y, turn L n c y := by
  have chain (j : Nat) : turn L n c (t+j-1) ∧ turn L n c (t+j) := by
    induction j with
    | zero => simpa using And.intro a b
    | succ j ih =>
      rw [Int.natCast_succ, ← Int.add_assoc, Int.add_sub_cancel]
      exact ⟨ih.2, next_turn hl hn hc hi hm ih.1 ih.2⟩
  intro y
  let k := max (t-y) 0
  have le : t ≤ y+k*((n:Int)-1) := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (n:Int)-1 by omega)
      (show 0 ≤ k by unfold k; omega)
    rw [Int.mul_one] at h
    unfold k at *
    omega
  apply (slide (p := turn L n c) (d := (n:Int)-1)
    (fun u => by rw [show u+((n:Int)-1)=u+n-1 by omega]; exact hm.right u) y k).mpr
  have h := (chain (y+k*((n:Int)-1)-t).toNat).2
  rwa [show t+((y+k*((n:Int)-1)-t).toNat : Int)=y+k*((n:Int)-1) by omega] at h

private def repeats (B : Int) (c : Int → Nat) (x : Int) : Prop :=
  ∀ j : Int, c (x+j*B) = c (x+(j+2)*B)

/- In the all-turn regime, an unmarked class modulo B = n-L has
   period two in its own coordinate. The property passes to the
   class obtained by adding L. -/
private theorem striped (hi : ∀ t, IdealStep L n c t) (hm : Moves L n c)
    (ht : ∀ t, turn L n c t) {x : Int} (bad : ¬mark n c x) (k : Nat) :
    repeats ((n:Int)-L) c (x+k*L) := by
  let B := (n:Int)-L
  have par (y j : Int) : mark n c y ↔ mark n c (y+j*B) := by
    have a := slide (p := mark n c) (d := (L:Int)-n)
      (fun t => by rw [show t+((L:Int)-n)=t+L-n by omega]; exact hm.left t) y (-j)
    rwa [show -j*((L:Int)-n)=j*B by unfold B; grind] at a
  have close (y : Int) (ny : ¬mark n c y) : c y = c (y+L) := by
    rcases (hi y).2.2.1 with h|h|h
    · exact False.elim (ht y h)
    · exact h
    · exact False.elim (ny h)
  have base (y : Int) (ny : ¬mark n c y) : repeats B c y := by
    intro j
    let u := y+j*B
    have nu : ¬mark n c u := fun h => ny ((par y j).mpr h)
    have z := close (y+(j+2)*B) (fun h => ny ((par y (j+2)).mpr h))
    rcases (hi (u+B)).1 with h|h
    · rw [show u+B+L-n=u by unfold B; omega,show u+B+L=u+n by unfold B; omega] at h
      exact False.elim (nu h)
    · rw [show u+B+L-n=u by unfold B; omega,
          show u+B+n=y+(j+2)*B+L by unfold u B; grind] at h
      exact h.trans z.symm
  induction k with
  | zero =>
    rw [Int.natCast_zero, Int.zero_mul, Int.add_zero]
    exact base x bad
  | succ k ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,← Int.add_assoc]
    let u := x+k*L
    by_cases h : mark n c u
    · have e (j : Int) : c (u+(j-1)*B) = c (u+L+j*B) := by
        have a := (par u (j-1)).mp h
        unfold mark at a
        rwa [show u+(j-1)*B+n=u+L+j*B by unfold B; grind] at a
      intro j
      change c (u+L+j*B) = c (u+L+(j+2)*B)
      rw [← e, ← e, show j+2-1=j-1+2 by omega]
      exact ih (j-1)
    · have e (j : Int) : c (u+j*B) = c (u+L+j*B) := by
        have a := close (u+j*B) (fun z => h ((par u j).mpr z))
        rwa [show u+j*B+L=u+L+j*B by omega] at a
      intro j
      change c (u+L+j*B) = c (u+L+(j+2)*B)
      rw [← e, ← e]
      exact ih j

private theorem stride {q : Nat} (hl : 5 ≤ L) (ho : L%2=1) (hq : 2 ≤ q)
    (hw : q+3 ≤ L) (he : n+2=q*(L+2)+L) :
    ∃ (k : Nat) (j : Int), 1 ≤ j*((n:Int)-L)-k*L ∧ j*((n:Int)-L)-k*L+3 ≤ L := by
  have a : ((n+2:Nat):Int) = ↑(q*(L+2)+L : Nat) := by rw [he]
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.mul_add] at a
  rw [Int.mul_comm (q:Int) 2] at a
  by_cases h : 2*q ≤ L-1
  · refine ⟨q,1,?_⟩
    omega
  by_cases h' : 2*q=L+1
  · refine ⟨3*q+2,3,?_⟩
    rw [Int.natCast_add,Int.natCast_mul,Int.add_mul,Int.mul_assoc]
    omega
  refine ⟨q+1,1,?_⟩
  rw [Int.natCast_add,Int.add_mul]
  omega

private theorem no_adjacent {q : Nat} (hl : 5 ≤ L) (ho : L%2=1) (hn : L < n)
    (hq : 2 ≤ q) (hw : q+3 ≤ L) (he : n+2=q*(L+2)+L)
    (hc : Proper L n (L+3) c) (hi : ∀ t, IdealStep L n c t)
    (hm : Moves L n c) (np : ¬Period n c) {t : Int}
    (a : turn L n c (t-1)) (b : turn L n c t) : False := by
  have ht := all_turns hl hn hc hi hm a b
  apply np
  intro x
  suffices mark n c x from Eq.symm this
  apply Classical.byContradiction
  intro bad
  have changed (k : Nat) (j : Int) : change L n c (x+k*L-j*((n:Int)-L)-1) := by
    refine ⟨ht _,?_⟩
    intro eq
    have a := striped hi hm ht bad k (-j-1)
    rw [show x+k*L+(-j-1)*((n:Int)-L)=x+k*L-j*((n:Int)-L)-1+L-n+1 by grind,
        show x+k*L+(-j-1+2)*((n:Int)-L)=x+k*L-j*((n:Int)-L)+n-L by grind] at a
    exact sep hn hc (by omega) (a.symm.trans eq.symm)
  obtain ⟨k,j,h1,h2⟩ := stride hl ho hq hw he
  have z := changed 0 0
  simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero, Int.sub_zero] at z
  have r := short_return hn hc hi hm (d := j*((n:Int)-L)-k*L) (by omega) h2 z
    (by rw [show x-1-(j*((n:Int)-L)-k*L)=x+k*L-j*((n:Int)-L)-1 by omega]; exact changed k j)
  rw [Int.sub_add_cancel] at r
  exact bad r

private theorem clear_turn {t : Int} (hl : 5 ≤ L) (hn : L < n) (hc : Proper L n (L+3) c)
    (hi : ∀ t, IdealStep L n c t) (hm : Moves L n c)
    (na : ∀ u, turn L n c (u-1) → turn L n c u → False)
    (h : turn L n c t) : change L n c t :=
  ⟨h, fun e => na t (hm.force _ (matched hl hn hc hi hm e).1) h⟩

private theorem sparse (hn : L < n) (hc : Proper L n (L+3) c)
    (hi : ∀ t, IdealStep L n c t) (hm : Moves L n c)
    (na : ∀ u, turn L n c (u-1) → turn L n c u → False)
    (cl : ∀ {u}, turn L n c u → change L n c u)
    {x y : Int} (tx : turn L n c x) (ty : turn L n c y) (hxy : x < y) :
    x + L - 2 ≤ y := by
  by_cases g : x+L-2 ≤ y
  · exact g
  have seed := short_return hn hc hi hm (t := y) (d := y-x)
    (by omega) (by omega) (cl ty) (by rw [show y-(y-x)=x by omega]; exact cl tx)
  exact False.elim (na (y+1) (by rwa [Int.add_sub_cancel]) (hm.force _ seed))

private theorem between {H : Int} (hh : H = (L:Int)-1) (hl : 5 ≤ L)
    (hs : ∀ {x y}, turn L n c x → turn L n c y → x < y → x+L-2 ≤ y)
    {x : Int} (orb : ∀ j : Int, turn L n c (x+j*H)) (j r : Int)
    (hr : 0 < r) (hr' : r < H) : ¬turn L n c (x+j*H+r) := by
  intro h
  have a := hs (orb j) h (by omega)
  have b := orb (j+1)
  rw [Int.add_mul,Int.one_mul] at b
  have u := hs h b (by omega)
  omega

private theorem quotient {q : Nat} (hl : 5 ≤ L) (hw : q+3 ≤ L)
    (hq : 0 < q) (he : n+2=q*(L+2)+L) {H : Int} (hh : H = (L:Int)-1)
    (hm : Moves L n c) {x : Int} (hx : mark n c x)
    (off : ∀ j r : Int, 0 < r → r < H → ¬turn L n c (x+j*H+r)) :
    ∃ w : Int, (n:Int)-L = w*H ∧ (3*w=H+5 ∨ 3*w=2*H+8) := by
  have tx : turn L n c (x+((n:Int)-L)) := by
    exact hm.force _ ((hm.left _).mpr (by
      rw [show x+((n:Int)-L)+L-n=x by omega]
      exact hx))
  have b : (n:Int)-L = (q:Int)*H+(3*q-2) := by
    have a : ((n+2:Nat):Int) = ↑(q*(L+2)+L : Nat) := by rw [he]
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at a
    grind
  have cut (i : Int) (lo : i*H < 3*q-2) (up : 3*q-2 < i*H+H) : False := by
    apply off (q+i) (3*q-2-i*H) (by omega) (by omega)
    rwa [show x+(q+i)*H+(3*q-2-i*H) = x+((n:Int)-L) by grind]
  have h : 3*(q:Int)-2 = H ∨ 3*(q:Int)-2 = 2*H := by
    by_cases lo : 3*(q:Int)-2 < H
    · exact False.elim (cut 0 (by omega) (by omega))
    by_cases hi : 2*H < 3*(q:Int)-2
    · exact False.elim (cut 2 (by omega) (by omega))
    by_cases eq : 3*(q:Int)-2 = H
    · exact .inl eq
    by_cases eq' : 3*(q:Int)-2 = 2*H
    · exact .inr eq'
    exact False.elim (cut 1 (by omega) (by omega))
  rcases h with h|h
  · exact ⟨(q:Int)+1,by grind,by omega⟩
  · exact ⟨(q:Int)+2,by grind,by omega⟩

/- Along the exceptional orbit the missing color is unchanged until
   the next turn. Compare the two ends of that interval. -/
private theorem hold {u : Int} (hm : Moves L n c) (a : change L n c u) (k : Nat)
    (b : ∀ r : Int, 0 < r → r ≤ k → ¬change L n c (u+r)) :
    free L n c (u+1+k) (c (u+n-1)) := by
  induction k with
  | zero => simpa using hm.leave _ a
  | succ k ih =>
    rw [Int.natCast_succ, ← Int.add_assoc]
    apply hm.stay
    · rw [show u+1+k=u+(1+k) by omega]
      exact b _ (by omega) (by omega)
    · exact ih (fun r hr hr' => b r hr (by omega))

private theorem mix {f : Int → Nat} {a b : Int} (ha : ∀ j, f (j+a) = f j)
    (hb : ∀ j, f (j+b) = f j) (u v j : Int) : f (j+u*a+v*b) = f j := by
  have m {d : Int} (h : ∀ i, f (i+d) = f i) (i k : Int) : f (i+k*d) = f i :=
    (slide (p := fun t => f t = f i) (d := d) (fun t => by rw [h]) i k).mp rfl
  rw [m hb, m ha]

/- Suppose H = L-1 and n-L = wH. On the turn class x+jH, the word
   C has two periods in its index j. The first comes from the two
   matches at x+jH+1. The second follows the matches across all H
   residue classes, using the color of the intervening hole. -/
private theorem orbit_periods (hl : 5 ≤ L) (hn : L < n) (hc : Proper L n (L+3) c)
    (hi : ∀ t, IdealStep L n c t) (hm : Moves L n c) {H w x : Int}
    (hh : H = (L:Int)-1) (hw : (n:Int)-L = w*H)
    (orb : ∀ j : Int, change L n c (x+j*H))
    (off : ∀ j r : Int, 0 < r → r < H → ¬turn L n c (x+j*H+r)) :
    let C := fun j : Int => c (x+j*H)
    (∀ j, C (j+(3*w+1)) = C j) ∧
    (∀ j, C (j+(2+(2-H)*w)) = C j) ∧
    (∀ j, C j = c (x+j*H+n)) := by
  let C := fun j : Int => c (x+j*H)
  let D := fun j : Int => c (x+j*H+1)
  have silent (j r : Int) (hr : 0 < r) (hr' : r < H) :
      c (x+j*H+r) = c (x+(j-w)*H+(r+1)) := by
    have e : c (x+j*H+r) = c (x+j*H+r+L-n+1) :=
      Classical.byContradiction (off j r hr hr')
    rwa [show x+j*H+r+L-n+1=x+(j-w)*H+(r+1) by grind] at e
  have dp (j : Int) : D (j+(3*w+1)) = D j := by
    let y := x+j*H+1
    have z : ¬mark n c y := fun h => off j 1 (by omega) (by omega) (hm.force y h)
    have a : c y = c (y+n-(L:Int)+n) := by
      rcases (hi (y+n-L)).1 with e|e
      · rw [show y+n-L+L-n=y by omega,show y+n-L+L=y+n by omega] at e
        exact False.elim (z e)
      · rwa [show y+n-L+L-n=y by omega] at e
    have s := silent (j+(3*w+1)) 1 (by omega) (by omega)
    rw [show x+(j+(3*w+1)-w)*H+(1+1)=y+n-(L:Int)+n by unfold y; grind] at s
    exact s.trans a.symm
  have gap (j : Int) : C j = D (j-2*w) := by
    let i := j-w-1
    have b := hold hm (orb i) (H-1).toNat (fun r h h' z => off i r h (by omega) z.1)
    rw [show x+i*H+1+((H-1).toNat : Int)=x+(j-w)*H by
      rw [Int.toNat_of_nonneg (by omega)]; unfold i; grind] at b
    have e := unique hn hc (hc.1 _) (hc.1 _) b (hm.enter _ (orb (j-w)))
    rwa [show x+i*H+n-1=x+j*H by unfold i; grind,
         show x+(j-w)*H+L-n+1=x+(j-2*w)*H+1 by grind] at e
  have marked (j : Int) : C j = c (x+j*H+n) := by
    have e := (gap j).trans (dp (j-2*w)).symm
    unfold D at e
    rwa [show x+(j-2*w+(3*w+1))*H+1=x+j*H+n by grind] at e
  refine ⟨?_, ?_, marked⟩
  · intro j
    change C _ = C _
    rw [gap, gap j, show j+(3*w+1)-2*w=j-2*w+(3*w+1) by omega,dp]
  · intro j
    have path (k : Nat) (hk : (k:Int) < H) :
        C j = c (x+(j+w+1-k*w)*H+(k+1)) := by
      induction k with
      | zero =>
        rw [show x+(j+w+1-(0:Nat)*w)*H+((0:Nat)+1)=x+j*H+n by
          simp only [Int.natCast_zero]; grind]
        exact marked j
      | succ k ih =>
        have a := (ih (by omega)).trans (silent (j+w+1-k*w) (k+1) (by omega) (by omega))
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.sub_sub]
        exact a
    have e := path (H-1).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega),
      show x+(j+w+1-(H-1)*w)*H+(H-1+1)=x+(j+(2+(2-H)*w))*H by grind] at e
    exact e.symm

private theorem no_mark {q : Nat} (hl : 5 ≤ L) (ho : L%2=1) (hn : L < n)
    (hq : 0 < q) (hw : q+3 ≤ L) (he : n+2=q*(L+2)+L)
    (hc : Proper L n (L+3) c) (hi : ∀ t, IdealStep L n c t)
    (x : Int) (hx : mark n c x) : False := by
  let H := (L:Int)-1
  have hh : H = (L:Int)-1 := rfl
  have hm := moves hl hn hc hi
  have np := no_n_cycle hl hn hw he hc
  have orb := orbit hm hx
  have hq2 : 2 ≤ q := by
    by_cases g : q=1
    · rw [g,Nat.one_mul] at he
      have cap := multi_lower (by omega) hn (one_iff.mp (show Can L n (L+3) from ⟨c,hc⟩))
      have u : (n-1)/L ≤ 1 := by
        apply Nat.le_of_not_gt
        intro gt
        have v := Nat.mul_le_mul_left L (show 2 ≤ (n-1)/L by omega)
        have w := Nat.mod_add_div (n-1) L
        omega
      have v := Nat.mul_le_mul_left (L+3) u
      omega
    omega
  have na (u : Int) := no_adjacent hl ho hn hq2 hw he hc hi hm np (t := u)
  have cl {u : Int} := clear_turn hl hn hc hi hm na (t := u)
  have off := between hh hl (sparse hn hc hi hm na cl) (x := x) orb
  obtain ⟨w,hb,casew⟩ := quotient hl hw hq he hh hm hx off
  obtain ⟨p,r,m⟩ := orbit_periods hl hn hc hi hm hh hb (x := x) (fun j => cl (orb j)) off
  let C := fun j : Int => c (x+j*H)
  have a (j : Int) : C (j+(H+4)) = C j := by
    have b := mix (f:=C) p r (H-2) 3 j
    rwa [show j+(H-2)*(3*w+1)+3*(2+(2-H)*w)=j+(H+4) by grind] at b
  rcases casew with z|z
  · have q2 := mix p a ((w+1)/2) (-((w+1)/2)) 0
    have ar : 0+(w+1)/2*(3*w+1)+ -((w+1)/2)*(H+4)=w+1 := by
      rw [Int.neg_mul,← Int.sub_eq_add_neg,Int.zero_add,← Int.mul_sub]
      rw [show 3*w+1-(H+4)=2 by omega]
      omega
    rw [ar] at q2
    have bad := (m 0).symm.trans q2.symm
    unfold C at bad
    rw [Int.zero_mul, Int.add_zero, show x+(w+1)*H=x+n-1 by grind] at bad
    exact sep hn hc (by omega) bad.symm
  · have q1 := mix p a 1 (-2) 0
    unfold C at q1
    rw [show 0+1*(3*w+1)+ -2*(H+4)=1 by omega,Int.zero_mul, Int.add_zero, Int.one_mul] at q1
    exact sep hn hc (by omega) q1.symm

end Ideal

/-- Across the entire critical band the four local conditions force a
    common period of 2n-L. No global repetition is assumed. -/
theorem ideal_band_period {L n q : Nat} (hl : 5 ≤ L) (ho : L%2=1)
    (hq : 0 < q) (hw : q+3 ≤ L) (he : n+2=q*(L+2)+L)
    {c : Int → Nat} (hc : Proper L n (L+3) c)
    (hi : ∀ t, IdealStep L n c t) : Period (2*n-L) c := by
  have h := Nat.mul_le_mul_right (L+2) (show 1 ≤ q by omega)
  rw [Nat.one_mul] at h
  have hn : L < n := by omega
  intro t
  rcases (hi (t+n-L)).1 with a|a
  · rw [show t+n-L+L-n=t by omega, show t+n-L+L=t+n by omega] at a
    exact False.elim (Ideal.no_mark hl ho hn hq hw he hc hi t a)
  · rw [show t+n-L+L-n=t by omega,show t+n-L+n=t+((2*n-L:Nat):Int) by omega] at a
    exact a.symm

/-- Every potential coloring at K+1 must exhibit a failure of at
    least one local matching condition. -/
theorem band_defect {L n q : Nat} (hl : 5 ≤ L) (ho : L%2=1)
    (hq : 0 < q) (hw : q+3 ≤ L) (he : n+2=q*(L+2)+L)
    {c : Int → Nat} (hc : Proper L n (L+3) c) :
    ∃ t, ¬IdealStep L n c t := by
  apply Classical.byContradiction
  intro bad
  have hp := ideal_band_period hl ho hq hw he hc
    (fun t => Classical.byContradiction (fun h => bad ⟨t,h⟩))
  have h := Nat.mul_le_mul_right (L+2) (show 1 ≤ q by omega)
  rw [Nat.one_mul] at h
  have cap := double_period_bound (T := 2*q) hl ho (by omega)
    (by omega) (by omega) (by rw [Nat.mul_assoc 2 q]; omega) hc hp
  rw [Nat.mul_sub,Nat.mul_one, Nat.mul_comm (L+3) (2*q),
      show L+3=L+2+1 by omega, Nat.mul_succ (2*q), Nat.mul_assoc 2 q] at cap
  omega

/-- The same obstruction for any total coloring satisfying the
    original one- and two-step constraints on the integers. -/
theorem square_band_defect {m a q : Nat} (hm : 2 ≤ m) (ha : m < a)
    (hq : 0 < q) (hw : q+3 ≤ 2*m+1) (he : a+m+1+2=q*(2*m+3)+(2*m+1))
    {c : Int → Nat} (hc : ∀ x, c x < 2*m+4)
    (hs : ∀ x y, SquareAdj m a x y → c x ≠ c y) :
    ∃ t, ¬IdealStep (2*m+1) (a+m+1) c t := by
  apply band_defect (q := q) (by omega) (by omega) hq hw he
  refine ⟨hc,?_⟩
  intro x d hd
  apply hs
  apply (square_adj_iff hm ha _ _).mpr
  rwa [show (x-(x+(d:Int))).natAbs = d by omega]

/-- In particular, the endpoint (6,154) requires a defect. -/
theorem defect_6_154 {c : Int → Nat} (hc : ∀ x, c x < 16)
    (hs : ∀ x y, SquareAdj 6 154 x y → c x ≠ c y) :
    ∃ t, ¬IdealStep 13 161 c t :=
  square_band_defect (q := 10) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc hs

end Spike
