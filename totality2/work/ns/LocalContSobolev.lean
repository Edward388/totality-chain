/-
  ns/LocalContSobolev.lean — T37 cycle 200: local continuation whose L^∞ input is the Wiener norm split into a low
  and a high part, each bounded by a Sobolev-type sum (Agmon's two halves).

  Lean 4 core plus ns/LocalContAgmon, ns/Agmon, lib/RingTac. With X = X_L + X_H (Σ_low |û| + Σ_high |û| ≥ ‖u‖_∞),
      X_L² ≤ 26k · Z,   X_H² ≤ 26w · P        (Agmon: W_low = 26K, W_high ≤ 26/(K + 1) = 26w)
  Agmon.agmon gives X² ≤ 52kZ + 52Pw, which is the split of AgmonOpt with a = b = 52:
    split_from_halves   X² ≤ 52 k Z + 52 P w
    local_cont_sobolev  local_cont_agmon with the split replaced by the two Sobolev halves at every step;
                        the constant is C = 2(52² + 52²) = 10816.
-/
import ns.LocalContAgmon
import ns.Agmon

namespace LocalContSobolev
open DetChain LibRing LibCS LibGron LibOF SerrinDiscrete SerrinSum SerrinRun SerrinAgmon DissBudgetS SelfBudget
  LocalCont LocalContAgmon

variable {R : Type} (K : CRing R)

def c26 : R := castN K 26
def c52 : R := castN K 52

theorem c52_eq : c52 K = K.add (c26 K) (c26 K) := by
  unfold c52 c26
  show castN K 52 = K.add (castN K 26) (castN K 26)
  -- castN is unary; 52 = 26 + 26 by induction on the second summand
  have h : ∀ a b : Nat, castN K (a + b) = K.add (castN K a) (castN K b) := by
    intro a b
    induction b with
    | zero => show castN K a = K.add (castN K a) K.zero; lib_ring
    | succ b ih =>
      show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
      rw [ih]; lib_ring
  exact h 26 26

/-- **The split from Agmon's two halves.** -/
theorem split_from_halves (P : Pos K) (XL XH k w Z Pp : R)
    (hL : le K P (K.mul XL XL) (K.mul (K.mul (c26 K) k) Z))
    (hH : le K P (K.mul XH XH) (K.mul (K.mul (c26 K) w) Pp)) :
    le K P (K.mul (K.add XL XH) (K.add XL XH))
      (K.add (K.mul (c52 K) (K.mul k Z)) (K.mul (c52 K) (K.mul Pp w))) := by
  have a := Agmon.agmon K (toCone K P) XL XH (K.mul (c26 K) k) (K.mul (c26 K) w) Z Pp
    (Le_of_le K P _ _ (by show le K P (K.mul XL XL) _; exact hL))
    (Le_of_le K P _ _ (by show le K P (K.mul XH XH) _; exact hH))
  have l := le_of_Le K P _ _ a
  unfold le at l ⊢
  rw [c52_eq]
  have e : sub K (K.add (K.mul (K.add (c26 K) (c26 K)) (K.mul k Z)) (K.mul (K.add (c26 K) (c26 K)) (K.mul Pp w)))
        (K.mul (K.add XL XH) (K.add XL XH))
      = sub K (K.add (K.add (K.mul (K.mul (c26 K) k) Z) (K.mul (K.mul (c26 K) k) Z))
          (K.add (K.mul (K.mul (c26 K) w) Pp) (K.mul (K.mul (c26 K) w) Pp)))
          (SumCS.sq K (K.add XL XH)) := by unfold SumCS.sq; lib_ring
  rw [e]; exact l

/-- **Local continuation from the Sobolev halves.** -/
theorem local_cont_sobolev (P : Pos K) (F : OF K P) (Z r s XL XH kc w : Nat → R) (h c ν M q q1 : R)
    (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hhν : K.mul h ν ≠ K.zero) (hr : ∀ k, K.mul (r k) (r k) = Z k)
    (step : ∀ k, le K P (Z (k + 1))
      (K.add (Z k) (K.mul h (sub K (K.mul (K.mul (K.mul c (K.add (XL k) (XH k))) (r k)) (s k))
        (K.mul ν (K.mul (s k) (s k)))))))
    (hM : P.nn M)
    (hkw : ∀ k, K.mul (K.add (kc k) K.one) (w k) = K.one)
    (h1 : ∀ k, le K P (K.mul (K.mul (kc k) (kc k)) (Z k)) (K.mul (s k) (s k)))
    (h2 : ∀ k, le K P (K.mul (s k) (s k)) (K.mul (K.mul (K.add (kc k) K.one) (K.add (kc k) K.one)) (Z k)))
    (hL : ∀ k, le K P (K.mul (XL k) (XL k)) (K.mul (K.mul (c26 K) (kc k)) (Z k)))
    (hH : ∀ k, le K P (K.mul (XH k) (XH k)) (K.mul (K.mul (c26 K) (w k)) (K.mul (s k) (s k))))
    (hq : P.nn q) (hq0 : q ≠ K.zero) (hq1 : le K P q1 K.one) (hq10 : sub K K.one q1 ≠ K.zero)
    (hM0 : le K P (Z 0) (K.mul M (sub K K.one q1))) (Nmax : Nat)
    (hα : ∀ N, N ≤ Nmax → le K P (alpha K P F h ν
      (K.add (K.add (K.mul (c52 K) (c52 K)) (K.mul (c52 K) (c52 K))) (K.add (K.mul (c52 K) (c52 K)) (K.mul (c52 K) (c52 K))))
      M (Z 0) N) (K.mul q q))
    (hβ : ∀ N, N ≤ Nmax → le K P (K.mul (amp K P F h c ν)
      (K.add (beta K P F h c ν
        (K.add (K.add (K.mul (c52 K) (c52 K)) (K.mul (c52 K) (c52 K))) (K.add (K.mul (c52 K) (c52 K)) (K.mul (c52 K) (c52 K))))
        M N) q)) q1) :
    ∀ N, N ≤ Nmax → le K P (Z N) M :=
  local_cont_agmon K P F Z r s (fun k => K.add (XL k) (XH k)) kc w h c ν (c52 K) (c52 K) M q q1 hh hν hν0 hhν hr
    step hM hkw h1 h2
    (fun k => split_from_halves K P (XL k) (XH k) (kc k) (w k) (Z k) (K.mul (s k) (s k)) (hL k) (hH k))
    hq hq0 hq1 hq10 hM0 Nmax hα hβ

end LocalContSobolev

#print axioms LocalContSobolev.c52_eq
#print axioms LocalContSobolev.split_from_halves
#print axioms LocalContSobolev.local_cont_sobolev
