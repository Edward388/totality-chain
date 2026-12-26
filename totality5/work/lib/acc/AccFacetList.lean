/-
  lib/acc/AccFacetList.lean — T46 shared library, P vs NP cell 5' (round 542). Facet count for an arbitrary set of
  input positions: subset XOR over a duplicate-free list L of positions (subXL); counting gates split as a part fixed
  off L plus the count on L (cnt_split); a gate ignoring a position of L has subset XOR false (subXL_zero); the subset
  XOR of a counting gate is the |L|-th mod-2 difference (subXL_cnt). For an XOR of 0/1-weight MOD_3 gates equal to
  the second count bit on n inputs and |L| >= 3, the top coefficients of the gates whose support contains L XOR to
  false (facet_countL).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFacetCount
namespace LibAccFacetList
set_option autoImplicit false
open LibAccDelta3 (T3 it)
open LibAccSubXor (ev upd sub sub_congr' sub_xor sub_ev cntB bself bne)
open LibAccSubXor2 (rotN ev_shift xor_self')
open LibAccSubXorTop (xsF b2f sub_b2 xsF)
open LibAccFacetCount (cntS cntS_all xsF_congr)

def memB : List Nat → Nat → Bool
  | [], _ => false
  | i :: L, j => Nat.beq j i || memB L j

def nd : List Nat → Bool
  | [] => true
  | i :: L => !memB L i && nd L

def subXL : List Nat → ((Nat → Bool) → Bool) → (Nat → Bool) → Bool
  | [], f, x => f x
  | i :: L, f, x => xor (subXL L f (upd x i false)) (subXL L f (upd x i true))

def cntL : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | i :: L, y => cond (y i) 1 0 + cntL L y

theorem beqT : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (beqT a b h)

theorem mem_cons_f (i : Nat) (L : List Nat) (j : Nat) (h : memB (i :: L) j = false) : j ≠ i ∧ memB L j = false := by
  have h' : (Nat.beq j i || memB L j) = false := h
  cases a : Nat.beq j i
  · rw [a, Bool.false_or] at h'
    exact ⟨fun e => by rw [e, bself] at a; exact Bool.noConfusion a, h'⟩
  · rw [a] at h'; exact Bool.noConfusion h'

theorem upd_ne (x : Nat → Bool) (i j : Nat) (v : Bool) (h : j ≠ i) : upd x i v j = x j := by
  show cond (Nat.beq j i) v (x j) = x j
  rw [bne j i h]; rfl

theorem upd_eq (x : Nat → Bool) (i : Nat) (v : Bool) : upd x i v i = v := by
  show cond (Nat.beq i i) v (x i) = v
  rw [bself]; rfl

theorem subXL_congr : ∀ (L : List Nat) (f f' : (Nat → Bool) → Bool) (x : Nat → Bool),
    (∀ y : Nat → Bool, (∀ j, memB L j = false → y j = x j) → f y = f' y) → subXL L f x = subXL L f' x
  | [], _, _, x, h => h x (fun _ _ => rfl)
  | i :: L, f, f', x, h => by
    show xor (subXL L f (upd x i false)) (subXL L f (upd x i true)) = xor (subXL L f' (upd x i false)) (subXL L f' (upd x i true))
    have a : ∀ v, subXL L f (upd x i v) = subXL L f' (upd x i v) := fun v =>
      subXL_congr L f f' (upd x i v) (fun y hy => h y (fun j hj => by
        obtain ⟨n1, n2⟩ := mem_cons_f i L j hj
        rw [hy j n2, upd_ne x i j v n1]))
    rw [a false, a true]

theorem subXL_shift (f : (Nat → Bool) → Bool) (i : Nat)
    (hf : ∀ y y' : Nat → Bool, (∀ j, j ≠ i → y j = y' j) → f y = f y') :
    ∀ L : List Nat, memB L i = false → ∀ x x' : Nat → Bool, (∀ j, j ≠ i → x j = x' j) → subXL L f x = subXL L f x'
  | [], _, x, x', h => hf x x' h
  | a :: L, hm, x, x', h => by
    obtain ⟨n1, n2⟩ := mem_cons_f a L i hm
    show xor (subXL L f (upd x a false)) (subXL L f (upd x a true)) = xor (subXL L f (upd x' a false)) (subXL L f (upd x' a true))
    have e : ∀ v, subXL L f (upd x a v) = subXL L f (upd x' a v) := fun v =>
      subXL_shift f i hf L n2 _ _ (fun j hj => by
        show cond (Nat.beq j a) v (x j) = cond (Nat.beq j a) v (x' j)
        rw [h j hj])
    rw [e false, e true]

theorem subXL_zero (f : (Nat → Bool) → Bool) (i : Nat)
    (hf : ∀ y y' : Nat → Bool, (∀ j, j ≠ i → y j = y' j) → f y = f y') :
    ∀ L : List Nat, memB L i = true → ∀ x : Nat → Bool, subXL L f x = false
  | [], h, _ => Bool.noConfusion h
  | a :: L, h, x => by
    show xor (subXL L f (upd x a false)) (subXL L f (upd x a true)) = false
    cases m : memB L i
    · have h' : (Nat.beq i a || memB L i) = true := h
      rw [m, Bool.or_false] at h'
      have e : i = a := beqT i a h'
      subst e
      rw [subXL_shift f i hf L m (upd x i false) (upd x i true) (fun j hj => by rw [upd_ne x i j false hj, upd_ne x i j true hj])]
      exact xor_self' _
    · rw [subXL_zero f i hf L m (upd x a false), subXL_zero f i hf L m (upd x a true)]; rfl

/-- **Subset XOR over L of g(E + count on L), E fixed off L, is the |L|-th difference.** -/
theorem subXL_cnt (g : Nat → Bool) : ∀ (L : List Nat) (E : (Nat → Bool) → Nat) (x : Nat → Bool), nd L = true →
    (∀ y y' : Nat → Bool, (∀ j, memB L j = false → y j = y' j) → E y = E y') →
    subXL L (fun y => g (E y + cntL L y)) x = sub L.length (fun w => g (E x + w))
  | [], _, _, _, _ => rfl
  | i :: L, E, x, hn, hE => by
    have hn' : (!memB L i && nd L) = true := hn
    have mi : memB L i = false := by
      cases a : memB L i
      · rfl
      · rw [a] at hn'; exact Bool.noConfusion hn'
    have ndL : nd L = true := by rw [mi] at hn'; exact hn'
    show xor (subXL L (fun y => g (E y + (cond (y i) 1 0 + cntL L y))) (upd x i false))
        (subXL L (fun y => g (E y + (cond (y i) 1 0 + cntL L y))) (upd x i true))
      = sub L.length (fun w => xor (g (E x + w)) (g (E x + (w + 1))))
    have hE' : ∀ y y' : Nat → Bool, (∀ j, memB L j = false → y j = y' j) →
        E y + cond (y i) 1 0 = E y' + cond (y' i) 1 0 := by
      intro y y' h
      rw [hE y y' (fun j hj => h j (mem_cons_f i L j hj).2), h i mi]
    have a : ∀ v, subXL L (fun y => g (E y + (cond (y i) 1 0 + cntL L y))) (upd x i v)
        = sub L.length (fun w => g (E x + cond v 1 0 + w)) := by
      intro v
      have q := subXL_cnt g L (fun y => E y + cond (y i) 1 0) (upd x i v) ndL hE'
      rw [upd_eq x i v, hE (upd x i v) x (fun j hj => upd_ne x i j v (mem_cons_f i L j hj).1)] at q
      rw [← q]
      exact subXL_congr L _ _ _ (fun y _ => by rw [Nat.add_assoc])
    rw [a false, a true, ← sub_xor]
    exact sub_congr' _ _ _ (fun w => by
      show xor (g (E x + 0 + w)) (g (E x + 1 + w)) = xor (g (E x + w)) (g (E x + w + 1))
      rw [Nat.add_zero, Nat.add_right_comm (E x) 1 w])

def Pm (L : List Nat) (P : Nat → Bool) : Nat → Bool := fun j => P j && !memB L j

theorem cntS_eqOn (P Q : Nat → Bool) (y : Nat → Bool) : ∀ n, (∀ j, j < n → P j = Q j) → cntS P y n = cntS Q y n
  | 0, _ => rfl
  | n + 1, h => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS Q y n + cond (Q n && y n) 1 0
    rw [cntS_eqOn P Q y n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem rem1 (P : Nat → Bool) (y : Nat → Bool) (i : Nat) (hP : P i = true) : ∀ n, i < n →
    cntS P y n = cntS (fun j => P j && !Nat.beq j i) y n + cond (y i) 1 0
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS (fun j => P j && !Nat.beq j i) y n + cond (P n && !Nat.beq n i && y n) 1 0 + cond (y i) 1 0
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | .inl e =>
      subst e
      rw [cntS_eqOn P (fun j => P j && !Nat.beq j i) y i (fun j hj => by rw [bne j i (Nat.ne_of_lt hj)]; cases P j <;> rfl),
        bself, hP]
      cases y i <;> rfl
    | .inr l =>
      rw [rem1 P y i hP n l, bne n i (fun e => Nat.ne_of_gt l e)]
      show _ = _ + cond (P n && true && y n) 1 0 + _
      rw [Bool.and_true]
      exact Nat.add_right_comm _ _ _

theorem cnt_split (y : Nat → Bool) (n : Nat) : ∀ (L : List Nat) (P : Nat → Bool), nd L = true →
    (∀ j, memB L j = true → P j = true ∧ j < n) → cntS P y n = cntS (Pm L P) y n + cntL L y
  | [], P, _, _ => cntS_eqOn P (Pm [] P) y n (fun j _ => by show P j = (P j && !false); cases P j <;> rfl)
  | i :: L, P, hn, hm => by
    have hn' : (!memB L i && nd L) = true := hn
    have mi : memB L i = false := by
      cases a : memB L i
      · rfl
      · rw [a] at hn'; exact Bool.noConfusion hn'
    have ndL : nd L = true := by rw [mi] at hn'; exact hn'
    have hmL : ∀ j, memB L j = true → P j = true ∧ j < n := fun j hj =>
      hm j (show (Nat.beq j i || memB L j) = true by rw [hj, Bool.or_true])
    have hi := hm i (show (Nat.beq i i || memB L i) = true by rw [bself]; rfl)
    rw [cnt_split y n L P ndL hmL]
    have hQ : Pm L P i = true := by show (P i && !memB L i) = true; rw [hi.1, mi]; rfl
    rw [rem1 (Pm L P) y i hQ n hi.2]
    show _ = cntS (Pm (i :: L) P) y n + (cond (y i) 1 0 + cntL L y)
    rw [← Nat.add_assoc]
    have e : cntS (fun j => Pm L P j && !Nat.beq j i) y n = cntS (Pm (i :: L) P) y n :=
      cntS_eqOn _ _ y n (fun j _ => by
        show (P j && !memB L j && !Nat.beq j i) = (P j && !(Nat.beq j i || memB L j))
        cases P j <;> cases memB L j <;> cases Nat.beq j i <;> rfl)
    rw [e, Nat.add_right_comm]

theorem cntS_off (P : Nat → Bool) (L : List Nat) (y y' : Nat → Bool) (h : ∀ j, memB L j = false → y j = y' j) :
    ∀ n, cntS (Pm L P) y n = cntS (Pm L P) y' n
  | 0 => rfl
  | n + 1 => by
    show cntS (Pm L P) y n + cond (P n && !memB L n && y n) 1 0 = cntS (Pm L P) y' n + cond (P n && !memB L n && y' n) 1 0
    rw [cntS_off P L y y' h n]
    cases a : memB L n
    · rw [h n a]
    · cases P n <;> rfl

theorem ign_cnt (P : Nat → Bool) (i : Nat) (hP : P i = false) (y y' : Nat → Bool) (h : ∀ j, j ≠ i → y j = y' j) :
    ∀ n, cntS P y n = cntS P y' n
  | 0 => rfl
  | n + 1 => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS P y' n + cond (P n && y' n) 1 0
    rw [ign_cnt P i hP y y' h n]
    cases Nat.decEq n i with
    | isTrue e => rw [e, hP]; rfl
    | isFalse ne => rw [h n ne]

def allL (P : Nat → Bool) : List Nat → Bool
  | [] => true
  | i :: L => P i && allL P L

theorem allL_t (P : Nat → Bool) : ∀ L, allL P L = true → ∀ j, memB L j = true → P j = true
  | [], _, _, h => Bool.noConfusion h
  | i :: L, h, j, hj => by
    have h' : (P i && allL P L) = true := h
    have hj' : (Nat.beq j i || memB L j) = true := hj
    cases a : P i
    · rw [a] at h'; exact Bool.noConfusion h'
    · rw [a, Bool.true_and] at h'
      cases b : Nat.beq j i
      · rw [b, Bool.false_or] at hj'; exact allL_t P L h' j hj'
      · rw [beqT j i b]; exact a

theorem allL_f (P : Nat → Bool) : ∀ L, allL P L = false → ∃ j, memB L j = true ∧ P j = false
  | [], h => Bool.noConfusion h
  | i :: L, h => by
    have h' : (P i && allL P L) = false := h
    cases a : P i
    · exact ⟨i, show (Nat.beq i i || memB L i) = true by rw [bself]; rfl, a⟩
    · rw [a, Bool.true_and] at h'
      obtain ⟨j, hj, hp⟩ := allL_f P L h'
      exact ⟨j, show (Nat.beq j i || memB L j) = true by rw [hj, Bool.or_true], hp⟩

theorem subXL_xor : ∀ (L : List Nat) (f g : (Nat → Bool) → Bool) (x : Nat → Bool),
    subXL L (fun y => xor (f y) (g y)) x = xor (subXL L f x) (subXL L g x)
  | [], _, _, _ => rfl
  | i :: L, f, g, x => by
    show xor (subXL L (fun y => xor (f y) (g y)) (upd x i false)) (subXL L (fun y => xor (f y) (g y)) (upd x i true))
      = xor (xor (subXL L f (upd x i false)) (subXL L f (upd x i true))) (xor (subXL L g (upd x i false)) (subXL L g (upd x i true)))
    rw [subXL_xor L f g, subXL_xor L f g]
    cases subXL L f (upd x i false) <;> cases subXL L f (upd x i true) <;>
      cases subXL L g (upd x i false) <;> cases subXL L g (upd x i true) <;> rfl

theorem subXL_false : ∀ (L : List Nat) (x : Nat → Bool), subXL L (fun _ => false) x = false
  | [], _ => rfl
  | i :: L, x => by
    show xor (subXL L (fun _ => false) (upd x i false)) (subXL L (fun _ => false) (upd x i true)) = false
    rw [subXL_false L, subXL_false L]; rfl

theorem subXL_xs (F : Nat → (Nat → Bool) → Bool) (L : List Nat) (x : Nat → Bool) : ∀ r,
    subXL L (xsF F r) x = xsF (fun g _ => subXL L (F g) x) r x
  | 0 => subXL_false L x
  | r + 1 => by
    show subXL L (fun y => xor (xsF F r y) (F r y)) x = xor (xsF (fun g _ => subXL L (F g) x) r x) (subXL L (F r) x)
    rw [subXL_xor, subXL_xs F L x r]

/-- **Facet count over any duplicate-free list L of at least 3 input positions below n.** -/
theorem facet_countL (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (L : List Nat)
    (hnd : nd L = true) (hlen : L.length = k + 3) (hlt : ∀ j, memB L j = true → j < n)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (x : Nat → Bool) :
    xsF (fun g _ => cond (allL (S g) L) (it (k + 3) (rotN (cntS (Pm L (S g)) x n) (t g))).a false) r x = false := by
  have Lq : subXL L (xsF (fun g y => ev (t g) (cntS (S g) y n)) r) x = subXL L (fun y => b2f (cntB y n)) x :=
    subXL_congr L _ _ x (fun y _ => hC y)
  rw [subXL_xs] at Lq
  have R : subXL L (fun y => b2f (cntB y n)) x = false := by
    have split : ∀ y : Nat → Bool, cntB y n = cntS (Pm L (fun _ => true)) y n + cntL L y := fun y => by
      rw [← cntS_all (fun _ => true) y n (fun _ _ => rfl)]
      exact cnt_split y n L (fun _ => true) hnd (fun j hj => ⟨rfl, hlt j hj⟩)
    refine Eq.trans (subXL_congr L _ (fun y => b2f (cntS (Pm L (fun _ => true)) y n + cntL L y)) x
      (fun y _ => by rw [split y])) ?_
    rw [subXL_cnt b2f L _ x hnd (fun y y' h => cntS_off _ L y y' h n), hlen]
    exact sub_b2 _ k
  rw [R] at Lq
  refine Eq.trans (xsF_congr _ _ x r (fun g _ => ?_)) Lq
  cases a : allL (S g) L
  · obtain ⟨i, hi, hp⟩ := allL_f (S g) L a
    exact (subXL_zero _ i (fun y y' h => by rw [ign_cnt (S g) i hp y y' h n]) L hi x).symm
  · have hall := allL_t (S g) L a
    show (it (k + 3) (rotN (cntS (Pm L (S g)) x n) (t g))).a = _
    rw [← hlen, ← sub_ev]
    refine Eq.symm (Eq.trans (subXL_congr L _ (fun y => ev (t g) (cntS (Pm L (S g)) y n + cntL L y)) x
      (fun y _ => by rw [cnt_split y n L (S g) hnd (fun j hj => ⟨hall j hj, hlt j hj⟩)])) ?_)
    rw [subXL_cnt (ev (t g)) L _ x hnd (fun y y' h => cntS_off _ L y y' h n)]
    exact sub_congr' _ _ _ (fun w => ev_shift _ (t g) w)

end LibAccFacetList

#print axioms LibAccFacetList.beqT
#print axioms LibAccFacetList.mem_cons_f
#print axioms LibAccFacetList.upd_ne
#print axioms LibAccFacetList.upd_eq
#print axioms LibAccFacetList.subXL_congr
#print axioms LibAccFacetList.subXL_shift
#print axioms LibAccFacetList.subXL_zero
#print axioms LibAccFacetList.subXL_cnt
#print axioms LibAccFacetList.cntS_eqOn
#print axioms LibAccFacetList.rem1
#print axioms LibAccFacetList.cnt_split
#print axioms LibAccFacetList.cntS_off
#print axioms LibAccFacetList.ign_cnt
#print axioms LibAccFacetList.allL_t
#print axioms LibAccFacetList.allL_f
#print axioms LibAccFacetList.subXL_xor
#print axioms LibAccFacetList.subXL_false
#print axioms LibAccFacetList.subXL_xs
#print axioms LibAccFacetList.facet_countL
