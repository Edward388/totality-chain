/-
  lib/CRealComplete.lean — T46 shared library: completeness of the Cauchy reals (Archimedean ordered field (K, P, F), 1 ≠ 0),
  without any choice: the rates of convergence are carried as data.
    hp k                    (1/2)^k
    hp_pos, hp_succ         (1/2)^k > 0, (1/2)^(k+1) = (1/2)^k · 1/2
    MR                      a real with its modulus as data: s, μ, |s_n − s_(μ k)| ≤ (1/2)^k for n ≥ μ k
    mr_cauchy, toCR         such a sequence is Cauchy; MR → CR
    diag                    the diagonal d_m = (X m)_(μ_m m)
    diag_step               |d_(m+1) − d_m| ≤ (D + 3)(1/2)^m   when CloseR (D (1/2)^m) (X (m+1)) (X m)
    diag_cauchy             the diagonal is Cauchy
    complete                X_m with geometric control CloseR (D (1/2)^m) (X (m+1)) (X m) converges: X_m → lim
  (CR carries its Cauchy modulus only as a Prop ∃, so a diagonal of arbitrary reals would need choice; MR is the data version.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IVTRoot
import lib.CRealLim

namespace LibCRealComplete
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCRealLim LibIVTRoot

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- (1/2)^k. -/
def hp (k : Nat) : R := LibGeomCauchy.pw K (hv K P F) k

theorem hp_succ (k : Nat) : hp K P F (k + 1) = K.mul (hp K P F k) (hv K P F) := rfl

include h10 in
theorem hp_nn (k : Nat) : P.nn (hp K P F k) := LibGeomCauchy.pw_nn K P (hv_nn K P F h10) k

include h10 in
theorem hp_pos (k : Nat) : PosE K P (hp K P F k) := by
  refine ⟨hp_nn K P F h10 k, fun e => h10 ?_⟩
  have t := LibGeomCauchy.pw_two K (hv_two K P F h10) k
  have z : K.mul (hp K P F k) (LibGeomCauchy.pw K (two K) k) = K.mul K.zero (LibGeomCauchy.pw K (two K) k) := by
    rw [e]
  have z2 : K.mul K.zero (LibGeomCauchy.pw K (two K) k) = K.zero := by lib_ring
  exact t.symm.trans (z.trans z2)

/-- A real number with its modulus of convergence as data. -/
structure MR where
  s : Nat → R
  μ : Nat → Nat
  spec : ∀ k n, μ k ≤ n → Close K P (hp K P F k) (s n) (s (μ k))

theorem two_hp (k : Nat) : K.mul (two K) (hp K P F k) = K.add (hp K P F k) (hp K P F k) := by
  unfold two; lib_ring

include h10 in
theorem mr_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) (x : MR K P F) : Cauchy K P x.s := fun e he => by
  obtain ⟨N, hN⟩ := pw_small K P F h10 arch (two K) (LibGeomCauchy.nn_two K P) he
  have hk := hN N (Nat.le_refl N)
  refine ⟨x.μ N, fun a b ha hb => ?_⟩
  have c := close_tri K P (x.spec N a ha) (close_symm K P (x.spec N b hb))
  apply close_mono K P _ c
  have hk' : le K P (K.mul (two K) (hp K P F N)) e := hk
  rw [two_hp] at hk'; exact hk'

/-- The Cauchy real of an MR. -/
def toCR (arch : ∀ x, ∃ n, le K P x (castN K n)) (x : MR K P F) : CR K P := ⟨x.s, mr_cauchy K P F h10 arch x⟩

/-- The diagonal of a sequence of MR reals. -/
def diag (X : Nat → MR K P F) (m : Nat) : R := (X m).s ((X m).μ m)

theorem nat_le_3 (a b c : Nat) : a ≤ a + b + c ∧ b ≤ a + b + c ∧ c ≤ a + b + c :=
  ⟨Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c),
   Nat.le_trans (Nat.le_add_left b a) (Nat.le_add_right _ c), Nat.le_add_left c _⟩

def three : R := K.add (K.add K.one K.one) K.one

theorem three_nn : P.nn (three K) :=
  P.nn_add _ _ (P.nn_add _ _ (LibOF.nn_one K P) (LibOF.nn_one K P)) (LibOF.nn_one K P)

include h10 in
theorem diag_step (arch : ∀ x, ∃ n, le K P x (castN K n)) (X : Nat → MR K P F) (D : R)
    (hX : ∀ m, CloseR K P (K.mul D (hp K P F m)) (toCR K P F h10 arch (X (m + 1))) (toCR K P F h10 arch (X m))) (m : Nat) :
    Close K P (K.mul (K.add D (three K)) (LibGeomCauchy.pw K (hv K P F) m)) (diag K P F X (m + 1)) (diag K P F X m) := by
  obtain ⟨N, hN⟩ := hX m (hp K P F m) (hp_pos K P F h10 m)
  have hn := nat_le_3 N ((X m).μ m) ((X (m + 1)).μ (m + 1))
  let n := N + (X m).μ m + (X (m + 1)).μ (m + 1)
  have c1 := hN n hn.1
  have c2 := (X (m + 1)).spec (m + 1) n hn.2.2
  have c3 := (X m).spec m n hn.2.1
  have c := close_tri K P (close_symm K P c2) (close_tri K P c1 c3)
  apply close_mono K P _ c
  show P.nn (sub K (K.mul (K.add D (three K)) (hp K P F m))
    (K.add (hp K P F (m + 1)) (K.add (K.add (K.mul D (hp K P F m)) (hp K P F m)) (hp K P F m))))
  have e := hv_hv K P F h10
  have q : sub K (K.mul (K.add D (three K)) (hp K P F m))
      (K.add (hp K P F (m + 1)) (K.add (K.add (K.mul D (hp K P F m)) (hp K P F m)) (hp K P F m)))
      = K.mul (hp K P F m) (hv K P F) := by
    rw [hp_succ]; unfold sub three
    lib_lc K [e] [K.neg (hp K P F m)]
  rw [q]; exact P.nn_mul _ _ (hp_nn K P F h10 m) (hv_nn K P F h10)

include h10 in
theorem diag_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) (X : Nat → MR K P F) (D : R) (hD : P.nn D)
    (hX : ∀ m, CloseR K P (K.mul D (hp K P F m)) (toCR K P F h10 arch (X (m + 1))) (toCR K P F h10 arch (X m))) :
    Cauchy K P (diag K P F X) :=
  LibGeomCauchy.geom_cauchy K P F arch (diag K P F X) (K.add D (three K)) (hv K P F)
    (P.nn_add _ _ hD (three_nn K P)) (hv_nn K P F h10) (hv_two K P F h10) (diag_step K P F h10 arch X D hX)

/-- The limit of a geometrically controlled sequence of MR reals. -/
def lim (arch : ∀ x, ∃ n, le K P x (castN K n)) (X : Nat → MR K P F) (D : R) (hD : P.nn D)
    (hX : ∀ m, CloseR K P (K.mul D (hp K P F m)) (toCR K P F h10 arch (X (m + 1))) (toCR K P F h10 arch (X m))) : CR K P :=
  ⟨diag K P F X, diag_cauchy K P F h10 arch X D hD hX⟩

include h10 in
/-- **Completeness of the reals**: a sequence of reals (moduli as data) with |X_(m+1) − X_m| ≤ D (1/2)^m converges. -/
theorem complete (arch : ∀ x, ∃ n, le K P x (castN K n)) (X : Nat → MR K P F) (D : R) (hD : P.nn D)
    (hX : ∀ m, CloseR K P (K.mul D (hp K P F m)) (toCR K P F h10 arch (X (m + 1))) (toCR K P F h10 arch (X m))) :
    Conv K P (fun m => toCR K P F h10 arch (X m)) (lim K P F h10 arch X D hD hX) := fun e he => by
  let D' := K.add D (three K)
  have hD' : P.nn D' := P.nn_add _ _ hD (three_nn K P)
  let C := K.add K.one (K.mul (two K) D')
  have hC : P.nn C := P.nn_add _ _ (LibOF.nn_one K P) (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) hD')
  obtain ⟨M, hM⟩ := pw_small K P F h10 arch C hC he
  refine ⟨M, fun m hm δ hδ => ⟨(X m).μ m + m, fun n hn => ?_⟩⟩
  have hn1 : (X m).μ m ≤ n := Nat.le_trans (Nat.le_add_right _ m) hn
  have hn2 : m ≤ n := Nat.le_trans (Nat.le_add_left m _) hn
  obtain ⟨k, hk⟩ := Nat.le.dest hn2
  have c1 := (X m).spec m n hn1
  have ct := LibGeomCauchy.close_tel K P (diag K P F X) D' (hv K P F) (diag_step K P F h10 arch X D hX) hD'
    (hv_nn K P F h10) m k
  rw [hk] at ct
  have c := close_tri K P c1 (close_symm K P ct)
  have b1 := LibGeomCauchy.tl_le K P D' (hv K P F) hD' (hv_nn K P F h10) (hv_two K P F h10) m k
  have b2 : le K P (K.add (hp K P F m) (LibGeomCauchy.tl K D' (hv K P F) m k))
      (K.add (hp K P F m) (K.mul (two K) (K.mul D' (hp K P F m)))) := le_add2 K P (le_refl K P _) b1
  have b3 : K.add (hp K P F m) (K.mul (two K) (K.mul D' (hp K P F m))) = K.mul C (hp K P F m) := by
    show _ = K.mul (K.add K.one (K.mul (two K) D')) (hp K P F m)
    lib_ring
  rw [b3] at b2
  have b4 := le_trans K P b2 (hM m hm)
  exact close_mono K P (le_trans K P b4 (le_add_pos K P e hδ.1)) c

end LibCRealComplete

#print axioms LibCRealComplete.hp_succ
#print axioms LibCRealComplete.hp_nn
#print axioms LibCRealComplete.hp_pos
#print axioms LibCRealComplete.two_hp
#print axioms LibCRealComplete.mr_cauchy
#print axioms LibCRealComplete.nat_le_3
#print axioms LibCRealComplete.three_nn
#print axioms LibCRealComplete.diag_step
#print axioms LibCRealComplete.diag_cauchy
#print axioms LibCRealComplete.complete
