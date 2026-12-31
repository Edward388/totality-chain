/-
  lib/PrattPrime.lean — T46 shared library, cycle 129: Pratt certificate 2 — if ℤ/(k+1) has an element of order k then k + 1 is prime.

    pow_ne            IsOrd a k ⇒ a^i ≠ a^j (i < j < k)   (no integral-domain hypothesis: cancel via C·A = 1)
    pow_nz            a^i ≠ 0
    dist_pows         [a^{n−1}, …, a^0] are pairwise distinct (n ≤ k)
    nzL k             nonzero residues [1, …, k] (length k)
    covers            every nonzero residue is some a^i (i < k)    (pigeonhole)
    prime_of_ord      IsOrd a k (ℤ/(k+1)), 1 ≤ k ⇒ LibZp.Prime1 k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrattOrd
import lib.PrimGen
import lib.ListLemmas
import lib.IntRing

namespace LibPratt2
open LibMod LibOrd LibSum LibPrimGen LibPoly LibDist LibZp

variable (k : Nat)

instance decZNk : DecidableEq (ZN k) := LibEulerCrit.decZN k

theorem pw_ZN (a : ZN k) (n : Nat) : LibSemi.pw (toSemi (znR k)) a n = LibRing.pw (znR k) a n :=
  LibPrimRoot.pw_eq (znR k) a n

theorem pow_ne (a : ZN k) (ho : IsOrd (toSemi (znR k)) a k) {i j : Nat} (hij : i < j) (hj : j < k) :
    LibRing.pw (znR k) a i ≠ LibRing.pw (znR k) a j := by
  intro e
  obtain ⟨d, hd⟩ := LibPrimGen.ex_add hij
  obtain ⟨r, hr⟩ := LibPrimGen.ex_add (Nat.lt_trans hij hj)
  have hk1 : LibRing.pw (znR k) a k = (znR k).one := by rw [← pw_ZN]; exact ho.2.1
  have hj' : LibRing.pw (znR k) a j = (znR k).mul (LibRing.pw (znR k) a i) (LibRing.pw (znR k) a (d + 1)) := by
    rw [hd, show i + d + 1 = i + (d + 1) by lib_nat, pw_add']
  have hk' : (znR k).mul (LibRing.pw (znR k) a (r + 1)) (LibRing.pw (znR k) a i) = (znR k).one := by
    rw [← hk1, congrArg (LibRing.pw (znR k) a) (hr.trans (show i + r + 1 = (r + 1) + i by lib_nat)), pw_add' (znR k) a (r + 1) i]
  have hA := e.trans hj'
  have hB : LibRing.pw (znR k) a (d + 1) = (znR k).one := by
    generalize LibRing.pw (znR k) a (d + 1) = B at hA ⊢
    generalize LibRing.pw (znR k) a (r + 1) = C at hk'
    generalize LibRing.pw (znR k) a i = A at hA hk'
    calc B = (znR k).mul ((znR k).mul C A) B := by rw [hk']; exact ((znR k).one_mul B).symm
      _ = (znR k).mul C ((znR k).mul A B) := (znR k).mul_assoc _ _ _
      _ = (znR k).mul C A := by rw [← hA]
      _ = (znR k).one := hk'
  have hdk : d + 1 < k := Nat.lt_of_le_of_lt (by rw [hd, show i + d + 1 = (d + 1) + i by lib_nat]; exact Nat.le_add_right _ _) hj
  exact ho.2.2 (d + 1) (Nat.succ_le_succ (Nat.zero_le d)) hdk (by rw [pw_ZN]; exact hB)

theorem one_ne_zero (hk : 1 ≤ k) : (znR k).one ≠ (znR k).zero := by
  intro h
  have := congrArg Subtype.val h
  have e1 : (znR k).one.val = 1 := md_of_lt (pos k) (Nat.succ_le_succ hk)
  have e0 : (znR k).zero.val = 0 := rfl
  rw [e1, e0] at this; exact Nat.noConfusion this

theorem pow_nz (a : ZN k) (ho : IsOrd (toSemi (znR k)) a k) (hk : 1 ≤ k) {i : Nat} (hi : i < k) :
    LibRing.pw (znR k) a i ≠ (znR k).zero := by
  intro h0
  obtain ⟨r, hr⟩ := LibPrimGen.ex_add hi
  have hk1 : LibRing.pw (znR k) a k = (znR k).one := by rw [← pw_ZN]; exact ho.2.1
  apply one_ne_zero k hk
  rw [← hk1, congrArg (LibRing.pw (znR k) a) (hr.trans (show i + r + 1 = i + (r + 1) by lib_nat)), pw_add' (znR k) a i (r + 1), h0]
  exact DetChain.zero_mul' (znR k) _

theorem mem_pl_of {a : ZN k} {j : Nat} : ∀ {n}, j < n → LibRing.pw (znR k) a j ∈ pl (znR k) a n
  | 0, h => absurd h (Nat.not_lt_zero j)
  | n + 1, h => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hl => exact List.Mem.tail _ (mem_pl_of hl)
    | inr he => rw [he]; exact List.Mem.head _

theorem dist_pows (a : ZN k) (ho : IsOrd (toSemi (znR k)) a k) : ∀ n, n ≤ k → Dist (pl (znR k) a n)
  | 0, _ => trivial
  | n + 1, hn => ⟨fun b hb e => by
      obtain ⟨j, hj, rfl⟩ := mem_pl (znR k) a hb
      exact pow_ne k a ho hj (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn) e,
    dist_pows a ho n (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn))⟩

def nzL : List (ZN k) := (LibList.rangeL k).map (fun j => mk k (j + 1))

theorem mem_nzL {x : ZN k} (hx : x ≠ (znR k).zero) : x ∈ nzL k := by
  have hv : x.val ≠ 0 := fun h => hx (LibMod.ext k (by rw [h]; rfl))
  cases hxv : x.val with
  | zero => exact absurd hxv hv
  | succ j =>
    have hlt : x.val < k + 1 := x.property
    rw [hxv] at hlt
    have hj : j < k := Nat.lt_of_succ_lt_succ hlt
    have := LibList.mem_map_of' (fun j => mk k (j + 1)) (LibList.mem_rangeL_of hj)
    rw [show mk k (j + 1) = x by rw [← hxv]; exact mk_val k x] at this
    exact this

/-- **Covering.** -/
theorem covers (a : ZN k) (ho : IsOrd (toSemi (znR k)) a k) (hk : 1 ≤ k) (x : ZN k) (hx : x ≠ (znR k).zero) :
    ∃ i, i < k ∧ LibRing.pw (znR k) a i = x := by
  cases mem_dec x (pl (znR k) a k) with
  | inl hm => obtain ⟨j, hj, e⟩ := mem_pl (znR k) a hm; exact ⟨j, hj, e.symm⟩
  | inr hn =>
    exfalso
    have hd : Dist (x :: pl (znR k) a k) := ⟨fun b hb e => hn (e ▸ hb), dist_pows k a ho k (Nat.le_refl k)⟩
    have hsub : ∀ y, y ∈ x :: pl (znR k) a k → y ∈ nzL k := by
      intro y hy
      cases hy with
      | head => exact mem_nzL k hx
      | tail _ hy' => obtain ⟨j, hj, rfl⟩ := mem_pl (znR k) a hy'; exact mem_nzL k (pow_nz k a ho hk hj)
    have := sub_len _ _ hd hsub
    have h1 : (x :: pl (znR k) a k).length = k + 1 := congrArg (· + 1) (len_pl (znR k) a k)
    have h2 : (nzL k).length = k := by unfold nzL; rw [LibList.len_map, LibList.len_rangeL]
    rw [h1, h2] at this
    exact Nat.lt_irrefl k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) this)

/-- **Order k ⇒ k + 1 prime.** -/
theorem prime_of_ord (a : ZN k) (ho : IsOrd (toSemi (znR k)) a k) (hk : 1 ≤ k) : Prime1 k := by
  intro d hd
  have hdpos : 0 < d := LibPrimePow.pos_of_dvd (pos k) hd
  have hdle : d ≤ k + 1 := LibOrd.le_of_dvd' (pos k) hd
  cases Nat.lt_or_eq_of_le hdle with
  | inr he => exact Or.inr he
  | inl hlt =>
    left
    -- x = [d] ≠ 0 is a^i, hence d·y ≡ 1
    have hx : mk k d ≠ (znR k).zero := fun h => by
      have := congrArg Subtype.val h
      rw [show (mk k d).val = d from md_of_lt (pos k) hlt] at this
      rw [show (znR k).zero.val = 0 from rfl] at this
      rw [this] at hdpos; exact Nat.lt_irrefl 0 hdpos
    obtain ⟨i, hi, hai⟩ := covers k a ho hk (mk k d) hx
    obtain ⟨r, hr⟩ := LibPrimGen.ex_add hi
    have hk1 : LibRing.pw (znR k) a k = (znR k).one := by rw [← pw_ZN]; exact ho.2.1
    have hprod : (znR k).mul (mk k d) (LibRing.pw (znR k) a (r + 1)) = (znR k).one := by
      rw [← hai, ← pw_add', congrArg (LibRing.pw (znR k) a) (show i + (r + 1) = k by rw [hr]; lib_nat), hk1]
    have hv := congrArg Subtype.val hprod
    generalize LibRing.pw (znR k) a (r + 1) = y at hv
    have hv0 : ((znR k).mul (mk k d) y).val = md (k + 1) ((mk k d).val * y.val) := rfl
    -- md (k+1) (d · yv) = 1
    have hv' : md (k + 1) (d * y.val) = 1 := by
      rw [hv0, show (mk k d).val = d from md_of_lt (pos k) hlt] at hv
      rw [hv]; exact md_of_lt (pos k) (Nat.succ_le_succ hk)
    generalize y.val = yv at hv'
    clear hv hv0 hprod hai
    have hs := spec (k + 1) (d * yv)
    rw [hv'] at hs
    -- d ∣ (k+1)·q and d·y = (k+1) q + 1 ⇒ d ∣ 1
    obtain ⟨c, hc⟩ := hd
    apply LibGcd.dvd_one'
    apply LibGcd.idv_nat
    refine ⟨Int.ofNat yv - Int.ofNat c * Int.ofNat (dv (k + 1) (d * yv)), ?_⟩
    have hs' : Int.ofNat (d * yv) = Int.ofNat ((k + 1) * dv (k + 1) (d * yv)) + 1 := by
      show Int.ofNat (d * yv) = Int.ofNat ((k + 1) * dv (k + 1) (d * yv) + 1); rw [← hs]
    show Int.ofNat 1 = Int.ofNat d * (Int.ofNat yv - Int.ofNat c * Int.ofNat (dv (k + 1) (d * yv)))
    generalize dv (k + 1) (d * yv) = q at hs' ⊢
    rw [hc] at hs'
    have h3 : Int.ofNat d * Int.ofNat yv = Int.ofNat d * Int.ofNat c * Int.ofNat q + 1 := hs'
    calc Int.ofNat 1 = Int.ofNat d * Int.ofNat yv - Int.ofNat d * Int.ofNat c * Int.ofNat q := by
          rw [h3]
          show (1 : Int) = Int.ofNat d * Int.ofNat c * Int.ofNat q + 1 - Int.ofNat d * Int.ofNat c * Int.ofNat q
          lib_int
      _ = _ := by lib_int

end LibPratt2

#print axioms LibPratt2.pow_ne
#print axioms LibPratt2.covers
#print axioms LibPratt2.prime_of_ord

#print axioms LibPratt2.pw_ZN
#print axioms LibPratt2.one_ne_zero
#print axioms LibPratt2.pow_nz
#print axioms LibPratt2.mem_pl_of
#print axioms LibPratt2.dist_pows
#print axioms LibPratt2.mem_nzL
