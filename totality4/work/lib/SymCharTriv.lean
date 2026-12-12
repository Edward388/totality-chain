/-
  lib/SymCharTriv.lean — T46 shared library (G1830–G1834): trivial-character sums over a finite field
  (LibKumTower.FFData, |K^×| = ℓE, ℓ = n + 2).

    ff_len          |els| = |K^×| + 1
    ff_card_zero    q·1 = 0  (q = |els|)
    sym_char_triv   Σ_x (x^E)^(ℓ(c+1)) = −1
    sym_char_zero   Σ_x (x^E)^0 = 0
    jac_triv        ℓ ∤ i ⇒ Σ_x (x^E)^i ((1−x)^E)^0 = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymCharSum
import lib.LLIff

namespace LibSymCharTriv
open DetChain LibRing LibMod LibKumTower LibKumUnits LibSum

variable {T : Type} (G : FFData T)

theorem ff_len : G.els.length = (erase G.dec G.K.zero G.els).length + 1 := by
  have h := len_erase G.dec G.K.zero (G.comp G.K.zero) G.dist
  rw [LibKumTower.len_eq, LibKumTower.len_eq] at h
  exact h.symm

theorem ff_card_zero : castN G.K G.els.length = G.K.zero := by
  rw [ff_len, G.hQ]
  cases h : G.e with
  | zero =>
    exfalso
    have e := G.hQ; rw [h] at e
    letI := G.dec
    obtain ⟨L, hL⟩ := LibSymFiber.len_pos (mem_erase G.dec G.K.zero G.one_ne (G.comp G.K.one))
    rw [hL] at e
    exact Nat.noConfusion (Nat.succ.inj e)
  | succ e' =>
    rw [LibLLIff.castN_pow, G.hch]
    show G.K.mul (pw G.K G.K.zero e') G.K.zero = G.K.zero; generalize pw G.K G.K.zero e' = u; lib_ring

variable (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)

include hU in
/-- **Σ_x χ(x)^(ℓ(c+1)) = −1.** -/
theorem sym_char_triv (c : Nat) :
    sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) ((n + 2) * (c + 1))) G.els = G.K.neg G.K.one := by
  letI := G.dec
  obtain ⟨N, hN, hfer⟩ := LibSymCharSum.units_pred G n E hU
  have hlen : G.els.length = N + 2 := by rw [ff_len, hN]
  have e : sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) ((n + 2) * (c + 1))) G.els
      = sum (toSemi G.K) (fun x => pw G.K x ((N + 1) * (c + 1))) G.els :=
    sum_ext_mem (toSemi G.K) _ _ G.els (fun x _ => by
      rw [← LibEuler.pw_mul_r, show E * ((n + 2) * (c + 1)) = (N + 1) * (c + 1) by rw [← hN, hU]; lib_nat])
  rw [e]
  exact LibFFSum.powsum_div G.K G.els G.dist G.comp N hlen hfer (by rw [← hlen]; exact ff_card_zero G) c

/-- **Σ_x χ(x)^0 = 0.** -/
theorem sym_char_zero (E : Nat) : sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) 0) G.els = G.K.zero := by
  have : ∀ l : List T, sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) 0) l = castN G.K l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show G.K.add (G.K.one) (sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) 0) l) = castN G.K (l.length + 1)
      rw [ih]; rfl
  rw [this]; exact ff_card_zero G

include hU in
/-- **Jacobi sum with the trivial character.** -/
theorem jac_triv (i : Nat) (hi : ¬ ∃ c, i = (n + 2) * c) :
    sum (toSemi G.K) (fun x => G.K.mul (pw G.K (pw G.K x E) i)
      (pw G.K (pw G.K (G.K.add G.K.one (G.K.neg x)) E) 0)) G.els = G.K.zero := by
  have e : sum (toSemi G.K) (fun x => G.K.mul (pw G.K (pw G.K x E) i)
      (pw G.K (pw G.K (G.K.add G.K.one (G.K.neg x)) E) 0)) G.els = sum (toSemi G.K) (fun x => pw G.K (pw G.K x E) i) G.els :=
    sum_ext_mem (toSemi G.K) _ _ G.els (fun x _ => by
      show G.K.mul (pw G.K (pw G.K x E) i) G.K.one = _; generalize pw G.K (pw G.K x E) i = u; lib_ring)
  rw [e]; exact LibSymCharSum.sym_char_gen G n E hU i hi

end LibSymCharTriv

#print axioms LibSymCharTriv.ff_len
#print axioms LibSymCharTriv.ff_card_zero
#print axioms LibSymCharTriv.sym_char_triv
#print axioms LibSymCharTriv.sym_char_zero
#print axioms LibSymCharTriv.jac_triv
