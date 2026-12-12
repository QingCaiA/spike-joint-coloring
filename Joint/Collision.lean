import Joint.Spacing

namespace Spike.Orbit

private theorem onto {D : Int} (d : 0 < D) (f : Int → Int)
    (bounds : ∀ x, 0 ≤ x → x < D → 0 ≤ f x ∧ f x < D)
    (inj : ∀ x y, 0 ≤ x → x < D → 0 ≤ y → y < D → f x = f y → x=y)
    (t : Int) (a : 0 ≤ t) (b : t < D) : ∃ x, 0 ≤ x ∧ x < D ∧ f x = t := by
  apply Classical.byContradiction
  intro bad
  let g := fun i : Nat => (f i).toNat
  let l := (List.range D.toNat).map g
  have unique : l.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ u h eq
    have := List.mem_range.mp u
    have := bounds i (by omega) (by omega)
    have := bounds j (by omega) (by omega)
    change (f i).toNat = (f j).toNat at eq
    have := inj i j (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have nod : (t.toNat :: l).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,unique⟩
    intro e
    obtain ⟨i,hi,he⟩ := List.mem_map.mp e
    have := List.mem_range.mp hi
    have := bounds i (by omega) (by omega)
    unfold g at he
    exact bad ⟨i,by omega,by omega,by omega⟩
  have size := nod.length_le_of_subset (l₂ := List.range D.toNat) (by
    intro i hi
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hi with h|h
    · omega
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    have := bounds j (by omega) (by omega)
    unfold g
    omega)
  simp [l] at size
  omega

private theorem block {a b i j M : Int} (h : a*M+i=b*M+j)
    (l : 0 ≤ i) (r : i < M) (l' : 0 ≤ j) (r' : j < M) : a=b ∧ i=j := by
  have step (u v : Int) (hu : u < v) : u*M+M ≤ v*M := by
    have := Int.mul_le_mul_of_nonneg_right (show u+1 ≤ v by omega) (show 0 ≤ M by omega)
    rw [Int.add_mul,Int.one_mul] at this
    omega
  by_cases e : a=b
  · rw [e] at h
    omega
  rcases Int.lt_trichotomy a b with w|w|w
  · have := step _ _ w
    omega
  · contradiction
  have := step _ _ w
  omega

private theorem decode {M k x : Int} (_hm : 0 < M) (hk : 0 < k)
    (ha : 0 ≤ x) (hb : x < k*M) :
    0 ≤ x/k ∧ x/k < M ∧ 0 ≤ x%k ∧ x%k < k ∧ x/k*k+x%k=x := by
  have a := Int.ediv_nonneg ha (show 0 ≤ k by omega)
  have b := (Int.ediv_lt_iff_lt_mul hk).mpr (show x < M*k by rw [Int.mul_comm]; exact hb)
  have c := Int.emod_nonneg x (show k ≠ 0 by omega)
  have d := Int.emod_lt_of_pos x hk
  have := Int.emod_add_mul_ediv x k
  rw [Int.mul_comm k] at this
  omega

private theorem encode {M k a i : Int} (hm : 0 < M)
    (h : 0 ≤ a) (h' : a < k) : 0 ≤ a*M+i%M ∧ a*M+i%M < k*M := by
  have := Int.mul_nonneg h (Int.le_of_lt hm)
  have b := Int.mul_le_mul_of_nonneg_right (show a+1 ≤ k by omega) (Int.le_of_lt hm)
  rw [Int.add_mul,Int.one_mul] at b
  have := Int.emod_nonneg i (show M ≠ 0 by omega)
  have := Int.emod_lt_of_pos i hm
  omega

namespace Lift
variable {L B M : Int} {c : Int → Nat} {J : Int → Int} (H : Lift L B M c J)
    (width : ∀ x, (c x : Int) < L+3)
include H

private theorem disjoint {u v s t : Int}
    (a : 0 ≤ u) (b : u < M) (d : 0 ≤ v) (e : v < M)
    (_lo : 0 ≤ s) (hi : s < L+3) (lt : 0 ≤ t) (_ht : t < L+3)
    (he : c (u*B) = c (v*B)) (hs : t ≤ s)
    (eq : (u*L+s)%M = (v*L+t)%M) : u=v ∧ s=t := by
  have := Int.emod_add_mul_ediv (u*L+s) M
  have := Int.emod_add_mul_ediv (v*L+t) M
  have z := H.spacing a b d e he (show 0 ≤ s-t by omega) (by omega)
    (r := (v*L+t)/M-(u*L+s)/M) (by
      rw [Int.sub_mul,Int.sub_mul,Int.mul_comm ( (v*L+t)/M),Int.mul_comm ((u*L+s)/M)]
      omega)
  omega

include width

/-- Every color has to tile a complete cycle by intervals of length L+3. -/
private theorem next {u : Int} (a : 0 ≤ u) (b : u < M) :
    ∃ v r, 0 ≤ v ∧ v < M ∧ c (u*B)=c (v*B) ∧ (v-u)*L=r*M+(L+3) ∧
      (∀ N, M=N*(L+3) → L ∣ r*B+2) := by
  let k := L+3
  let f := fun x : Int => (c (x/k*B) : Int)*M+(x/k*L+x%k)%M
  have hk : 0 < k := by have := H.size; unfold k; omega
  have hm := H.pos.2
  have h (i : Int) : (c (i*B) : Int) < k := width _
  have inj (x y : Int) (ax : 0 ≤ x) (bx : x < k*M) (ay : 0 ≤ y) (by' : y < k*M)
      (eq : f x = f y) : x=y := by
    obtain ⟨a₁,b₁,l₁,r₁,e₁⟩ := decode hm hk ax bx
    obtain ⟨a₂,b₂,l₂,r₂,e₂⟩ := decode hm hk ay by'
    unfold f at eq
    obtain ⟨ec,er⟩ := block eq (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm)
      (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm)
    have he := Int.ofNat_inj.mp ec
    by_cases le : y%k ≤ x%k
    · obtain ⟨eu,es⟩ := H.disjoint a₁ b₁ a₂ b₂ l₁ r₁ l₂ r₂ he le er
      rw [eu,es] at e₁
      omega
    obtain ⟨eu,es⟩ := H.disjoint a₂ b₂ a₁ b₁ l₂ r₂ l₁ r₁ he.symm (by omega) er.symm
    omega
  have bound := encode (i := u*L+k) hm (by omega) (h u)
  obtain ⟨x,ax,bx,eq⟩ := onto (Int.mul_pos hk hm) f
    (fun i _ _ => encode hm (by omega) (h _)) inj _ bound.1 bound.2
  obtain ⟨a₁,b₁,l₁,r₁,_⟩ := decode hm hk ax bx
  unfold f at eq
  obtain ⟨ec,er⟩ := block eq (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm)
  have he := (Int.ofNat_inj.mp ec).symm
  let v := x/k
  let r := (v*L+x%k)/M - (u*L+k)/M
  have eq' : (v-u)*L=r*M+(k-x%k) := by
    have := Int.emod_add_mul_ediv (v*L+x%k) M
    have := Int.emod_add_mul_ediv (u*L+k) M
    unfold r
    rw [Int.sub_mul,Int.sub_mul,Int.mul_comm ((v*L+x%k)/M),Int.mul_comm ((u*L+k)/M)]
    unfold v at *
    omega
  have ek : k=L+3 := rfl
  have z := H.spacing a b a₁ b₁ he (by omega : 0 ≤ k-x%k) (by omega) eq'
  exact ⟨v,r,a₁,b₁,he,by omega,(z.resolve_left (by omega)).2⟩

private theorem walk (m : Nat) :
    ∃ v r, 0 ≤ v ∧ v < M ∧ c 0 = c (v*B) ∧ v*L=r*M+m*(L+3) ∧
      (∀ N, M=N*(L+3) → L ∣ r*B+2*m) := by
  induction m with
  | zero =>
    have := H.pos
    exact ⟨0,0,by omega,by omega,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨v,r,a,b,e,u,d⟩ := ih
    obtain ⟨v',r',a',b',e',u',d'⟩ := H.next width a b
    refine ⟨v',r+r',a',b',e.trans e',?_,?_⟩
    · rw [Int.natCast_succ,Int.add_mul,Int.add_mul,Int.one_mul]
      rw [Int.sub_mul] at u'
      omega
    intro N hN
    have := Int.dvd_add (d N hN) (d' N hN)
    rw [Int.natCast_succ,Int.add_mul,show r*B+r'*B+2*((m:Int)+1)=r*B+2*m+(r'*B+2) by omega]
    exact this

theorem collision : False := by
  have hl := H.size
  have hr := H.range
  have hp := H.pos
  have hw := H.width
  let N := M/(L+3)
  let R := M%(L+3)
  have hN : 0 ≤ N := Int.ediv_nonneg (by omega) (by omega)
  have b : R < L+3 := Int.emod_lt_of_pos _ (by omega)
  have a : 0 ≤ R := Int.emod_nonneg _ (by omega)
  have d : R+N*(L+3)=M := by rw [Int.mul_comm N]; exact Int.emod_add_mul_ediv _ _
  obtain ⟨v,r,hv,hv',e,eq,w⟩ := H.walk width N.toNat
  rw [Int.toNat_of_nonneg hN] at eq w
  have u := H.spacing hv hv' (by omega : (0:Int) ≤ 0) hp.2
    (by simpa using e.symm) a (show R ≤ L+3 by omega)
    (r := -r-1) (by rw [Int.sub_mul,Int.sub_mul,Int.neg_mul,Int.one_mul,Int.zero_mul]; omega)
  have hv0 : v=0 := by omega
  rw [hv0,Int.zero_mul] at eq
  have ne : M=N*(L+3) := by omega
  have er : r= -1 := by
    apply Int.eq_of_mul_eq_mul_right (show M ≠ 0 by omega)
    rw [Int.neg_mul, Int.one_mul]
    omega
  have ww := w N ne
  rw [er,Int.neg_mul,Int.one_mul] at ww
  have dv : L ∣ 2*(N+4) := by
    obtain ⟨k,hk⟩ := ww
    exact ⟨k+L-1,by grind⟩
  have d' := halve H.odd dv
  have lo : L < N+4 := by
    by_cases bad : N ≤ L-4
    · have s := Int.mul_le_mul_of_nonneg_right bad (show 0 ≤ L+3 by omega)
      rw [← ne,show (L-4)*(L+3)=L*L-L-12 by grind] at s
      omega
    omega
  have hi : N+4 < 2*L := by
    by_cases bad : 2*L-4 ≤ N
    · have s := Int.mul_le_mul_of_nonneg_right bad (show 0 ≤ L+3 by omega)
      rw [← ne,show (2*L-4)*(L+3)=2*(L*L)+2*L-12 by grind] at s
      omega
    omega
  have := Int.le_of_dvd (show 0 < N+4-L by omega) (Int.dvd_sub d' (Int.dvd_refl L))
  omega

end Lift
/-- Even the two outside matching conditions alone are impossible.
    In particular the central matches in IdealStep are not needed here. -/
theorem endpoint {L n : Nat} (hl : 11 ≤ L) (ho : L%2=1) (he : n+8=L*L)
    {c : Int → Nat} (hc : Proper L n (L+3) c) : ¬Linked L n c := by
  intro h
  obtain ⟨x,M,J,H⟩ := lift hl ho he hc h
  exact H.collision (fun i => by have := hc.1 (x+i); omega)

end Spike.Orbit
