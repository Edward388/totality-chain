/-
  ym/VAltLt — T45, W-pos single-ball route (W2): the alternating-sum bound of R2aBoole.alt_abs with the termwise
  bound needed only below the length (the Boole remainder reads Δ^K G only at j < n):
      alt_abs_lt   (∀ i < N, |a i| ≤ b i)  ⇒  n ≤ N  ⇒  |Alt_n(a)| ≤ Σ_{i<n} b i
      pos_lt       B ≤ head_k(G, n),  (∀ j < n, |Δ^k G j| ≤ M),  n·M ≤ B  ⇒  0 ≤ 2^k·Alt_n(G)
  Lean 4 core only, no axioms.
-/
import ym.R2aBoole
import ym.VBoolePos

namespace VAltLt

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem alt_abs_lt (a b : Nat → R) (N : Nat) (h : ∀ i, i < N → O.le (K.neg (b i)) (a i) ∧ O.le (a i) (b i)) : ∀ n, n ≤ N →
    O.le (K.neg (sumN K b n)) (BooleAlt.alt K a n) ∧ O.le (BooleAlt.alt K a n) (sumN K b n)
  | 0, _ => by
    have e : K.neg (sumN K b 0) = K.zero := by show K.neg K.zero = K.zero; lib_ring
    rw [e]
    exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, hn => by
    have ih := alt_abs_lt a b N h n (Nat.le_trans (Nat.le_succ n) hn)
    have hb := h n hn
    have t := R2aBoole.sgn_bd K O n (a n) (b n) hb.1 hb.2
    exact R2aHelp.add2 K O _ _ _ _ ih t

/-- **positivity from a bound below the length** -/
theorem pos_lt (G : Nat → R) (n k : Nat) (B M : R) (hh : O.le B (BooleAlt.head K G n k))
    (hM : ∀ j, j < n → O.le (K.neg M) (BooleAlt.dltK K G k j) ∧ O.le (BooleAlt.dltK K G k j) M)
    (hB : O.le (sumN K (fun _ => M) n) B) :
    O.le K.zero (K.mul (BooleAlt.two K k) (BooleAlt.alt K G n)) := by
  have a := alt_abs_lt K O (BooleAlt.dltK K G k) (fun _ => M) n hM n (Nat.le_refl n)
  exact VBoolePos.pos K O G n k B hh ⟨O.le_trans _ _ _ (R2aAbs.negle K O _ _ hB) a.1, O.le_trans _ _ _ a.2 hB⟩

end VAltLt

#print axioms VAltLt.alt_abs_lt
#print axioms VAltLt.pos_lt
