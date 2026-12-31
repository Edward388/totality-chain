/-
  lib/NewtonRevZ.lean — T46 shared library: Newton reversal for every list (zeros allowed).

    esym_swap     e_j(a :: b :: l) = e_j(b :: a :: l)
    zero_front    0 ∈ l ⇒ some l' with |l'| + 1 = |l| has e_j(l) = e_j(0 :: l') for all j
    ni_zero       NI a b' l' ⇒ NI a (b'+1) (0 :: l')           (adding a zero keeps Newton)
    rev_all       Newton at k = j+1 for all lists of every length (all k ≤ j+1)  ⇒  Newton at n − k for every list
  Equality with zero is assumed decidable (hdec). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonRev

namespace LibNewtonRevZ
open DetChain LibRing YMChain LibNewton LibNewtonB LibNewtonLast LibNewtonK2 LibEsymRev LibPascalLC LibNewtonRev

variable {R : Type} (K : CRing R)

theorem esym_swap (a b : R) (l : List R) : ∀ j, esym K (a :: b :: l) j = esym K (b :: a :: l) j
  | 0 => rfl
  | 0 + 1 => by
    show K.add (esym K (b :: l) 1) (K.mul a (esym K (b :: l) 0)) = K.add (esym K (a :: l) 1) (K.mul b (esym K (a :: l) 0))
    rw [esym_cons', esym_cons', esym_zero, esym_zero, esym_zero]; lib_ring
  | j + 2 => by
    show K.add (esym K (b :: l) (j + 2)) (K.mul a (esym K (b :: l) (j + 1)))
      = K.add (esym K (a :: l) (j + 2)) (K.mul b (esym K (a :: l) (j + 1)))
    rw [esym_cons', esym_cons', esym_cons', esym_cons']; lib_ring

theorem esym_cong (a : R) (l l' : List R) (h : ∀ j, esym K l j = esym K l' j) : ∀ j, esym K (a :: l) j = esym K (a :: l') j
  | 0 => rfl
  | j + 1 => by rw [esym_cons', esym_cons', h, h]

theorem esym_zero_cons (l : List R) : ∀ j, esym K (K.zero :: l) j = esym K l j
  | 0 => by rw [esym_zero, esym_zero]
  | j + 1 => by rw [esym_cons']; lib_ring

theorem zero_front : ∀ l : List R, List.Mem K.zero l →
    ∃ l' : List R, l'.length + 1 = l.length ∧ ∀ j, esym K l j = esym K (K.zero :: l') j
  | _, List.Mem.head as => ⟨as, rfl, fun _ => rfl⟩
  | _, @List.Mem.tail _ _ b as hm => by
    obtain ⟨t, ht, he⟩ := zero_front as hm
    refine ⟨b :: t, by show t.length + 1 + 1 = as.length + 1; rw [ht], fun j => ?_⟩
    exact (esym_cong K b as (K.zero :: t) he j).trans (esym_swap K b K.zero t j)

theorem mem_of_pr (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (O : ORing K) (h10 : K.one ≠ K.zero) :
    ∀ l : List R, pr K l = K.zero → List.Mem K.zero l
  | [], h => absurd h h10
  | x :: l, h => by
    rcases hdec x with hx | hx
    · rw [hx]; exact List.Mem.head l
    · rcases hdec (pr K l) with hp | hp
      · exact List.Mem.tail x (mem_of_pr hdec O h10 l hp)
      · exact absurd h (mul_ne K O x (pr K l) hx hp)

variable (O : ORing K)

/-- Adding a zero keeps Newton's inequality (k fixed, n − k grows by one). -/
theorem ni_zero (h10 : K.one ≠ K.zero) (a b' : Nat) (l' : List R) (h : NI K O a b' l') : NI K O a (b' + 1) (K.zero :: l') := by
  unfold NI at h ⊢
  rw [esym_zero_cons, esym_zero_cons, esym_zero_cons]
  have hB2 := LibLCHeat.castN_nonneg K O (b' + 2)
  have h1 := O.mul_le_mul_right _ _ (castN K (b' + 2)) h hB2
  have hsq := sq_nn K O (K.mul (castN K (a + 1)) (esym K l' (a + 1)))
  have h2 := O.add_le_add _ _ _ _ h1 hsq
  have hc0 := LibLCHeat.castN_nonneg K O (b' + 1)
  apply O.pos_cancel _ _ (castN K (b' + 1)) hc0 (LibNewtonK2.castN_succ_ne_zero K O h10 b')
  change O.le (K.add (K.mul (K.mul (K.mul (K.mul (castN K (a + 1)) (castN K (a + 2))) (K.add K.one (castN K b'))) (K.mul (esym K l' a) (esym K l' (a + 2)))) (K.add K.one (K.add K.one (castN K b')))) K.zero)
    (K.add (K.mul (K.mul (K.mul (K.mul (castN K (a + 1)) (castN K (a + 1))) (castN K b')) (K.mul (esym K l' (a + 1)) (esym K l' (a + 1)))) (K.add K.one (K.add K.one (castN K b'))))
      (K.mul (K.mul (castN K (a + 1)) (esym K l' (a + 1))) (K.mul (castN K (a + 1)) (esym K l' (a + 1))))) at h2
  change O.le (K.mul (K.mul (K.mul (K.mul (castN K (a + 1)) (castN K (a + 2))) (K.add K.one (K.add K.one (castN K b')))) (K.mul (esym K l' a) (esym K l' (a + 2)))) (K.add K.one (castN K b')))
    (K.mul (K.mul (K.mul (K.mul (castN K (a + 1)) (castN K (a + 1))) (K.add K.one (castN K b'))) (K.mul (esym K l' (a + 1)) (esym K l' (a + 1)))) (K.add K.one (castN K b')))
  exact congr_le K O (by lib_ring) (by lib_ring) h2

theorem ni_transfer (a b : Nat) (x y : List R) (he : ∀ i, esym K x i = esym K y i) (h : NI K O a b y) : NI K O a b x := by
  unfold NI at h ⊢
  rw [he, he, he]; exact h

/-- Newton at k = n (b = 0) is trivial: e_{n+1} = 0. -/
theorem ni_top (a : Nat) (l : List R) (hl : l.length = a + 1) : NI K O a 0 l := by
  unfold NI
  rw [esym_big K l (a + 2) (by rw [hl]; exact Nat.lt_succ_self _)]
  exact congr_le K O (show K.zero = _ by show K.zero = K.mul _ (K.mul _ K.zero); lib_ring)
    (show K.zero = _ by show K.zero = K.mul (K.mul _ K.zero) _; lib_ring) (O.le_refl K.zero)

/-- One step: Newton at k for all lists of this length, and Newton at n − k + ... for the one-shorter lists, give the reversal. -/
theorem rev_step (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (j m' : Nat) (x : List R)
    (hlen : x.length = j + 1 + (m' + 1)) (HJ : ∀ (l : List R), l.length = j + 1 + (m' + 1) → NI K O j (m' + 1) l)
    (lower : ∀ l' : List R, l'.length = j + 1 + m' → NI K O m' j l') : NI K O m' (j + 1) x := by
  rcases hdec (pr K x) with hp | hp
  · obtain ⟨l', hl', he⟩ := zero_front K x (mem_of_pr K hdec O h10 x hp)
    exact ni_transfer K O m' (j + 1) x (K.zero :: l') he (ni_zero K O h10 m' j l' (lower l' (Nat.succ.inj (hl'.trans hlen))))
  · exact rev_ne K O h10 j m' x hlen.symm hp (HJ (uu K x) ((len_uu K x).trans hlen))

/-- **Newton reversal for every list.** If Newton's inequality holds at k = j + 1 for all lists of every length
    and every j ≤ J, then for every j ≤ J it holds at k = n − (j + 1) for every list of length n. -/
theorem rev_all (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (J : Nat)
    (H : ∀ j, j ≤ J → ∀ m (l : List R), l.length = j + 1 + m → NI K O j m l) :
    ∀ j, j ≤ J → ∀ m' (x : List R), x.length = j + 1 + (m' + 1) → NI K O m' (j + 1) x := by
  intro j
  induction j with
  | zero =>
    intro hj m' x hlen
    exact rev_step K O hdec h10 0 m' x hlen (fun l hl => H 0 hj (m' + 1) l hl)
      (fun l' hl' => ni_top K O m' l' (hl'.trans (Nat.add_comm 1 m')))
  | succ j' ih =>
    intro hj m' x hlen
    exact rev_step K O hdec h10 (j' + 1) m' x hlen (fun l hl => H (j' + 1) hj (m' + 1) l hl)
      (fun l' hl' => ih (Nat.le_trans (Nat.le_succ j') hj) m' l' (hl'.trans (Nat.succ_add (j' + 1) m')))

end LibNewtonRevZ

#print axioms LibNewtonRevZ.esym_swap
#print axioms LibNewtonRevZ.zero_front
#print axioms LibNewtonRevZ.ni_zero
#print axioms LibNewtonRevZ.rev_all

#print axioms LibNewtonRevZ.esym_cong
#print axioms LibNewtonRevZ.esym_zero_cons
#print axioms LibNewtonRevZ.mem_of_pr
#print axioms LibNewtonRevZ.ni_transfer
#print axioms LibNewtonRevZ.ni_top
#print axioms LibNewtonRevZ.rev_step
