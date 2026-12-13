/-
  ns/LocalContAgmon.lean — T37 cycle 197: the two order frameworks agree, and LocalCont with the Agmon bound proved
  (AgmonOpt) instead of assumed.

  Lean 4 core plus ns/LocalCont, ns/AgmonOpt, lib/RingTac.
    toCone, le_of_Le, Le_of_le   a positivity cone (lib, `Pos`/`le`) is a cone of NSChain (`Cone`/`Le`), and the two
                                 orders coincide — so the Cone-side results (Agmon, AgmonOpt, TriadSum, …) and the
                                 Pos-side results (Gronwall, SerrinRun, LocalCont, …) combine
    agmon_step                   AgmonOpt in the form LocalCont needs: X⁴ ≤ C Z P with C = 2(a² + b²)
    local_cont_agmon             LocalCont whose Agmon hypothesis is replaced by the hypotheses of AgmonOpt at
                                 every step (X_k² ≤ a k_k Z_k + b P_k w_k, (k_k + 1) w_k = 1, k_k² Z_k ≤ P_k ≤
                                 (k_k + 1)² Z_k: the dyadic Agmon split at the cut k_k ≈ √(P_k/Z_k))
-/
import ns.LocalCont
import ns.AgmonOpt

namespace LocalContAgmon
open DetChain LibRing LibCS LibGron LibOF SerrinDiscrete SerrinSum SerrinRun SerrinAgmon DissBudgetS SelfBudget
  LocalCont

variable {R : Type} (K : CRing R)

def toCone (P : Pos K) : NSChain.Cone K :=
  { nn := P.nn, nn_zero := P.nn_zero, nn_add := P.nn_add, nn_mul := P.nn_mul, nn_sq := P.nn_sq }

theorem le_of_Le (P : Pos K) (x y : R) (h : NSChain.Le K (toCone K P) x y) : le K P x y := by
  cases h with
  | intro d hd =>
    unfold le
    rw [← hd.2, show sub K (K.add x d) x = d by lib_ring]
    exact hd.1

theorem Le_of_le (P : Pos K) (x y : R) (h : le K P x y) : NSChain.Le K (toCone K P) x y :=
  ⟨sub K y x, h, by lib_ring⟩

/-- **AgmonOpt in LocalCont form.** -/
theorem agmon_step (P : Pos K) (X a b k w Z Pp : R) (hZ : P.nn Z) (hP : P.nn Pp)
    (hkw : K.mul (K.add k K.one) w = K.one)
    (h1 : le K P (K.mul (K.mul k k) Z) Pp) (h2 : le K P Pp (K.mul (K.mul (K.add k K.one) (K.add k K.one)) Z))
    (hXb : le K P (K.mul X X) (K.add (K.mul a (K.mul k Z)) (K.mul b (K.mul Pp w)))) :
    le K P (K.mul (K.mul X X) (K.mul X X))
      (K.mul (K.add (K.add (K.mul a a) (K.mul a a)) (K.add (K.mul b b) (K.mul b b))) (K.mul Z Pp)) := by
  have o := AgmonOpt.opt K (toCone K P) X a b k w Z Pp (P.nn_sq X) hZ hP hkw
    (Le_of_le K P _ _ h1) (Le_of_le K P _ _ h2) (Le_of_le K P _ _ hXb)
  have l := le_of_Le K P _ _ o
  unfold le at l ⊢
  have e : sub K (K.mul (K.add (K.add (K.mul a a) (K.mul a a)) (K.add (K.mul b b) (K.mul b b))) (K.mul Z Pp))
        (K.mul (K.mul X X) (K.mul X X))
      = sub K (K.add (K.add (K.mul (K.mul a a) (K.mul Z Pp)) (K.mul (K.mul a a) (K.mul Z Pp)))
             (K.add (K.mul (K.mul b b) (K.mul Z Pp)) (K.mul (K.mul b b) (K.mul Z Pp))))
          (K.mul (SumCS.sq K X) (SumCS.sq K X)) := by unfold SumCS.sq; lib_ring
  rw [e]; exact l

/-- **Local continuation with the Agmon bound proved.** -/
theorem local_cont_agmon (P : Pos K) (F : OF K P) (Z r s X kc w : Nat → R) (h c ν a b M q q1 : R)
    (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hhν : K.mul h ν ≠ K.zero) (hr : ∀ k, K.mul (r k) (r k) = Z k)
    (step : ∀ k, le K P (Z (k + 1))
      (K.add (Z k) (K.mul h (sub K (K.mul (K.mul (K.mul c (X k)) (r k)) (s k)) (K.mul ν (K.mul (s k) (s k)))))))
    (hM : P.nn M)
    (hkw : ∀ k, K.mul (K.add (kc k) K.one) (w k) = K.one)
    (h1 : ∀ k, le K P (K.mul (K.mul (kc k) (kc k)) (Z k)) (K.mul (s k) (s k)))
    (h2 : ∀ k, le K P (K.mul (s k) (s k)) (K.mul (K.mul (K.add (kc k) K.one) (K.add (kc k) K.one)) (Z k)))
    (hXb : ∀ k, le K P (K.mul (X k) (X k))
      (K.add (K.mul a (K.mul (kc k) (Z k))) (K.mul b (K.mul (K.mul (s k) (s k)) (w k)))))
    (hq : P.nn q) (hq0 : q ≠ K.zero) (hq1 : le K P q1 K.one) (hq10 : sub K K.one q1 ≠ K.zero)
    (hM0 : le K P (Z 0) (K.mul M (sub K K.one q1))) (Nmax : Nat)
    (hα : ∀ N, N ≤ Nmax → le K P (alpha K P F h ν (K.add (K.add (K.mul a a) (K.mul a a)) (K.add (K.mul b b) (K.mul b b)))
      M (Z 0) N) (K.mul q q))
    (hβ : ∀ N, N ≤ Nmax → le K P (K.mul (amp K P F h c ν)
      (K.add (beta K P F h c ν (K.add (K.add (K.mul a a) (K.mul a a)) (K.add (K.mul b b) (K.mul b b))) M N) q)) q1) :
    ∀ N, N ≤ Nmax → le K P (Z N) M := by
  have hZ : ∀ k, P.nn (Z k) := fun k => by rw [← hr k]; exact P.nn_sq _
  exact local_cont K P F Z r s X h c ν _ M q q1 hh hν hν0 hhν hr step
    (P.nn_add _ _ (P.nn_add _ _ (P.nn_sq a) (P.nn_sq a)) (P.nn_add _ _ (P.nn_sq b) (P.nn_sq b))) hM
    (fun k => agmon_step K P (X k) a b (kc k) (w k) (Z k) (K.mul (s k) (s k)) (hZ k) (P.nn_sq _) (hkw k) (h1 k) (h2 k)
      (hXb k))
    hq hq0 hq1 hq10 hM0 Nmax hα hβ

end LocalContAgmon

#print axioms LocalContAgmon.le_of_Le
#print axioms LocalContAgmon.Le_of_le
#print axioms LocalContAgmon.agmon_step
#print axioms LocalContAgmon.local_cont_agmon
