/-
  lib/SymIdx3.lean — T46 shared library (G1805–G1809): more rules for the symbol exponent LibSymIdx.idx
  (finite field, |K^×| = ℓE, w of order ℓ, ℓ = n + 2).

    idx_rebase      ab ≡ 1 (mod ℓ): idx_(w^a) x = (b·idx_w x) mod ℓ
    idx_zeta        idx w = E mod ℓ
    idx_eq_iff      idx x = idx y ⇔ x^E = y^E;   idx_fiber  ⇔ x y′ is an ℓ-th power (y y′ = 1)
    idx_red_frob    char p: idx(red(σ_p α)) = (p·idx(red α)) mod ℓ
    idx_neg         ℓ odd ⇒ idx(−x) = idx x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymIdx2
import lib.SymFiber

namespace LibSymIdx3
open DetChain LibRing LibMod LibKumTower LibKumUnits LibSymIdx LibTPoly LibPhiRed LibSigmaPhi

variable {T : Type} (G : FFData T) (n E : Nat) (w : T)
  (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E) (hw : pw G.K w (n + 2) = G.K.one)
  (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one)

include hU hw ho in
/-- **Change of base root.** -/
theorem idx_rebase (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (x : T) (hx : x ≠ G.K.zero) :
    idx G n E (pw G.K w a) x = md (n + 2) (idx G n E w x * b) := by
  have hwa : pw G.K (pw G.K w a) (n + 2) = G.K.one := by
    rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hw]; exact LibFermat.pw_one G.K a
  have hoa := LibConjProd.ord_pow G.K n w hw ho a b q hab
  obtain ⟨h1, e1⟩ := idx_spec G n E w hU hw ho x hx
  obtain ⟨h2, e2⟩ := idx_spec G n E (pw G.K w a) hU hwa hoa x hx
  have e : pw G.K x E = pw G.K (pw G.K w a) (md (n + 2) (idx G n E w x * b)) := by
    rw [e1, LibSymExp.sym_rebase G.K n w hw a b q _ hab]; exact LibSymRed.sym_red_zeta G.K n _ hwa _
  exact LibFieldSym.w_inj G.K G.nozd n _ hwa hoa G.one_ne _ _ h2 (md_lt (Nat.succ_pos (n + 1)) _) (e2.symm.trans e)

include hU hw ho in
theorem idx_zeta : idx G n E w w = md (n + 2) E := by
  have hw0 := LibFieldSym.w_ne_zero G.K n w hw G.one_ne
  obtain ⟨h1, e1⟩ := idx_spec G n E w hU hw ho w hw0
  exact LibFieldSym.w_inj G.K G.nozd n w hw ho G.one_ne _ _ h1 (md_lt (Nat.succ_pos (n + 1)) _)
    (e1.symm.trans (LibSymRed.sym_red_zeta G.K n w hw E))

include hU hw ho in
theorem idx_eq_iff (x y : T) (hx : x ≠ G.K.zero) (hy : y ≠ G.K.zero) :
    idx G n E w x = idx G n E w y ↔ pw G.K x E = pw G.K y E := by
  obtain ⟨h1, e1⟩ := idx_spec G n E w hU hw ho x hx
  obtain ⟨h2, e2⟩ := idx_spec G n E w hU hw ho y hy
  refine ⟨fun h => by rw [e1, e2, h], fun h => ?_⟩
  exact LibFieldSym.w_inj G.K G.nozd n w hw ho G.one_ne _ _ h1 h2 (e1.symm.trans (h.trans e2))

include hU hw ho in
theorem idx_fiber (x y y' : T) (hx : x ≠ G.K.zero) (hyy : G.K.mul y y' = G.K.one) :
    idx G n E w x = idx G n E w y ↔ ∃ z, G.K.mul x y' = pw G.K z (n + 2) := by
  have hy : y ≠ G.K.zero := fun h => G.one_ne (by rw [← hyy, h]; lib_ring)
  exact Iff.trans (idx_eq_iff G n E w hU hw ho x y hx hy) (LibSymFiber.sym_fiber G n E hU x y y' hx hyy)

include hU hw ho in
theorem idx_red_frob (hn : 1 ≤ n) (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN G.K (p1 + 1) = G.K.zero)
    (b q : Nat) (hab : (p1 + 1) * b = 1 + q * (n + 2)) (α : TP Int n) (ha : redP G.K n w α ≠ G.K.zero) :
    idx G n E w (redP G.K n w (sig n (p1 + 1) α)) = md (n + 2) (idx G n E w (redP G.K n w α) * (p1 + 1)) := by
  have h1 : w ≠ G.K.one := fun e => ho 1 (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos n)) (by
    show G.K.mul G.K.one w = G.K.one; rw [e]; lib_ring)
  rw [LibSymFrob.frob_redP G.K G.nozd n hn p1 hp hc b q hab w hw h1 α]
  exact LibSymIdx2.idx_pow G n E w hU hw ho _ ha _

include hU in
theorem idx_neg (r : Nat) (hr : n + 2 = 2 * r + 1) (x : T) : idx G n E w (G.K.neg x) = idx G n E w x := by
  show @fi T G.dec G.K w (pw G.K (G.K.neg x) E) (n + 2) = @fi T G.dec G.K w (pw G.K x E) (n + 2)
  rw [show G.K.neg x = G.K.mul (G.K.neg G.K.one) x by lib_ring, LibEuler.mul_pw_r, LibSymExp.sym_neg_one G n E hU r hr,
    show G.K.mul G.K.one (pw G.K x E) = pw G.K x E by lib_ring]

end LibSymIdx3

#print axioms LibSymIdx3.idx_rebase
#print axioms LibSymIdx3.idx_zeta
#print axioms LibSymIdx3.idx_eq_iff
#print axioms LibSymIdx3.idx_fiber
#print axioms LibSymIdx3.idx_red_frob
#print axioms LibSymIdx3.idx_neg
