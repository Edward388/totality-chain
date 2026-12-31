/-
  lib/acc/AccSig3Mod3.lean — T46 shared library, P vs NP cell 5' (round 704). **Depth-2 MOD_3-XOR circuits deciding
  Sigma_3-SAT.** An XOR of MOD_3 gates on words y of length N = |tB| (tB the b2 template of AccB2Proj) that decides
  Sig3Lang there, with r small gates (repetition-free, fan-in <= s) and large gates generated mod 3 by k position
  lists on all y of length N, gives n^2 <= 4 M s^2 r + 2 M n with M = 28 (k + 2) (sig3_mod3). Proof: project by
  tB (AccProjG3, injective by AccB2Inj), the decider computes bit 1 of the count of x (AccB2Proj); projected large
  gates are affine in the projected lists and are replaced by gates on repeated lists with the constant moved into
  the gate function (big_rep), so the linear hypothesis of AccMod3LinG.mod3_gates holds.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Inj
namespace LibAccSig3Mod3
set_option autoImplicit false
open LibAccBinCnf (fill fillB cst tCnfB)
open LibAccSig3Bin (Sig3Lang encSig3 hdr)
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6C (fm)
open LibAccTop6G (getB)
open LibAccTop6W (nd)
open LibAccTop6LinR (csum)
open LibAccMod3Lin (G3 pw4 xor3 Gen3)
open LibAccProjG3 (pj kc pg pgL fm_fill xor3_fill len_pj nd_pj len_app)
open LibAccB2Proj (tmplB encB_fill wfB lang_iff)
open LibAccB2Cnf (cX ctr)
open LibAccB2Inj (inj_tB)
open LibMod (md)

theorem cX_cons (b : Bool) (w : List Bool) : ∀ m, cX (getB (b :: w)) (m + 1) = cond b 1 0 + cX (getB w) m
  | 0 => by show 0 + cond b 1 0 = cond b 1 0 + 0; rw [Nat.zero_add, Nat.add_zero]
  | m + 1 => by
    show cX (getB (b :: w)) (m + 1) + cond (getB w m) 1 0 = cond b 1 0 + (cX (getB w) m + cond (getB w m) 1 0)
    rw [cX_cons b w m]
    generalize cond b 1 0 = a; generalize cX (getB w) m = c; generalize cond (getB w m) 1 0 = d; lib_nat

theorem cX_getB : ∀ x : List Bool, cX (getB x) x.length = cnt x
  | [] => rfl
  | b :: w => by
    show cX (getB (b :: w)) (w.length + 1) = cond b 1 0 + cnt w
    rw [cX_cons, cX_getB w]

theorem xor3_app (x : List Bool) : ∀ A B : List G3, xor3 x (A ++ B) = xor (xor3 x A) (xor3 x B)
  | [], _ => (Bool.false_xor _).symm
  | g :: A, B => by
    show xor (g.2 (md 3 (fm x (pw4 1 g.1)))) (xor3 x (A ++ B)) = xor (xor (g.2 (md 3 (fm x (pw4 1 g.1)))) (xor3 x A)) (xor3 x B)
    rw [xor3_app x A B, Bool.xor_assoc]

def repL : Nat → List Nat → List Nat
  | 0, _ => []
  | c + 1, P => P ++ repL c P

theorem pw4_app (w : Nat) : ∀ a b : List Nat, pw4 w (a ++ b) = pw4 w a ++ pw4 w b
  | [], _ => rfl
  | p :: a, b => congrArg ((p, w) :: ·) (pw4_app w a b)

theorem fm_app (x : List Bool) : ∀ a b : List (Nat × Nat), fm x (a ++ b) = fm x a + fm x b
  | [], b => (Nat.zero_add _).symm
  | e :: a, b => by
    show cond (getB x e.1) e.2 0 + fm x (a ++ b) = cond (getB x e.1) e.2 0 + fm x a + fm x b
    rw [fm_app x a b, Nat.add_assoc]

theorem fm_rep (x : List Bool) (P : List Nat) : ∀ c, fm x (pw4 1 (repL c P)) = c * fm x (pw4 1 P)
  | 0 => (Nat.zero_mul _).symm
  | c + 1 => by
    show fm x (pw4 1 (P ++ repL c P)) = (c + 1) * fm x (pw4 1 P)
    rw [pw4_app, fm_app, fm_rep x P c, Nat.succ_mul, Nat.add_comm]

def combL (c : Nat → Nat) (Q : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => combL c Q k ++ repL (c k) (Q k)

theorem fm_comb (x : List Bool) (c : Nat → Nat) (Q : Nat → List Nat) : ∀ k,
    fm x (pw4 1 (combL c Q k)) = csum c (fun i => fm x (pw4 1 (Q i))) k
  | 0 => rfl
  | k + 1 => by
    show fm x (pw4 1 (combL c Q k ++ repL (c k) (Q k))) = csum c (fun i => fm x (pw4 1 (Q i))) k + c k * fm x (pw4 1 (Q k))
    rw [pw4_app, fm_app, fm_comb x c Q k, fm_rep]

/-- csum splits over sums of forms. -/
theorem csum_add (c u v : Nat → Nat) : ∀ k, csum c (fun i => u i + v i) k = csum c u k + csum c v k
  | 0 => rfl
  | k + 1 => by
    show csum c (fun i => u i + v i) k + c k * (u k + v k) = csum c u k + c k * u k + (csum c v k + c k * v k)
    rw [csum_add c u v k, Nat.left_distrib]
    generalize csum c u k = A; generalize csum c v k = B; generalize c k * u k = C; generalize c k * v k = D; lib_nat

theorem csum_congr' (c u v : Nat → Nat) : ∀ k, (∀ i, i < k → u i = v i) → csum c u k = csum c v k :=
  LibAccTop6LinRk.csum_congr c u v

/-- Moving a constant: from md 3 (a + F) = md 3 (S + C) get md 3 F = md 3 (S + 2 a + C). -/
theorem md3_shift (a F S C : Nat) (h : md 3 (a + F) = md 3 (S + C)) : md 3 F = md 3 (S + 2 * a + C) := by
  have h3 : (0 : Nat) < 3 := Nat.succ_pos 2
  have e1 : md 3 F = md 3 (2 * a + (a + F)) := by
    rw [show 2 * a + (a + F) = F + 3 * a by lib_nat, LibMod.md_add_mul h3]
  rw [e1, ← LibMod.md_add_r h3, h, LibMod.md_add_r h3, show 2 * a + (S + C) = S + 2 * a + C by lib_nat]

/-- Replacement gate for a projected large gate. -/
def rg (c : Nat → Nat) (Q : Nat → List Nat) (k d : Nat) (g : G3) : G3 :=
  (combL c Q k, fun v => g.2 (md 3 (d + v)))

theorem len_fill (f : Nat → Bool) : ∀ t : List (Bool ⊕ Nat), (fill f t).length = t.length
  | [] => rfl
  | _ :: t => by show (fill f t).length + 1 = t.length + 1; rw [len_fill f t]

/-- The b2 template. -/
def tB (W n : Nat) : List (Bool ⊕ Nat) := cst (hdr W) ++ tCnfB W (tmplB n)

theorem pgL_app (t : List (Bool ⊕ Nat)) : ∀ A B : List G3, pgL t (A ++ B) = pgL t A ++ pgL t B
  | [], _ => rfl
  | g :: A, B => congrArg (pg t g :: ·) (pgL_app t A B)

theorem len_pgL (t : List (Bool ⊕ Nat)) : ∀ C : List G3, (pgL t C).length = C.length
  | [] => rfl
  | _ :: C => by show (pgL t C).length + 1 = C.length + 1; rw [len_pgL t C]

theorem mem_pgL (t : List (Bool ⊕ Nat)) (g : G3) : ∀ C : List G3, g ∈ pgL t C → ∃ g0, g0 ∈ C ∧ g = pg t g0
  | [], h => nomatch h
  | g1 :: C, h => by
    cases h with
    | head => exact ⟨g1, List.Mem.head _, rfl⟩
    | tail _ h2 =>
      obtain ⟨g0, h0, e⟩ := mem_pgL t g C h2
      exact ⟨g0, List.Mem.tail _ h0, e⟩

/-- **Projected large gates replaced by linear ones.** -/
theorem big_rep (W n k : Nat) (Q : Nat → List Nat) : ∀ Cb : List G3, Gen3 (tB W n).length k Q Cb →
    ∃ Cb2 : List G3, (∀ x : List Bool, xor3 x Cb2 = xor3 x (pgL (tB W n) Cb)) ∧
      Gen3 n k (fun i => pj (tB W n) (Q i)) Cb2
  | [], _ => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | g :: Cb, hG => by
    obtain ⟨Cb2, h1, h2⟩ := big_rep W n k Q Cb (fun g' hg' => hG g' (List.Mem.tail _ hg'))
    obtain ⟨c, hc⟩ := hG g (List.Mem.head _)
    let t := tB W n
    let d := csum c (fun i => kc t (Q i)) k + 2 * kc t g.1
    refine ⟨rg c (fun i => pj t (Q i)) k d (pg t g) :: Cb2, fun x => ?_, fun g' hg' => ?_⟩
    · have hx := hc (fill (getB x) t) (len_fill _ _)
      rw [fm_fill, csum_congr' c _ (fun i => kc t (Q i) + fm x (pw4 1 (pj t (Q i)))) k (fun i _ => fm_fill x t (Q i)),
        csum_add] at hx
      have hs := md3_shift _ _ _ _ hx
      show xor ((pg t g).2 (md 3 (d + md 3 (fm x (pw4 1 (combL c (fun i => pj t (Q i)) k)))))) (xor3 x Cb2)
        = xor ((pg t g).2 (md 3 (fm x (pw4 1 (pg t g).1)))) (xor3 x (pgL t Cb))
      rw [h1 x, LibMod.md_add_r (Nat.succ_pos 2), fm_comb]
      show xor ((pg t g).2 (md 3 (d + csum c (fun i => fm x (pw4 1 (pj t (Q i)))) k))) (xor3 x (pgL t Cb))
        = xor ((pg t g).2 (md 3 (fm x (pw4 1 (pj t g.1))))) (xor3 x (pgL t Cb))
      rw [hs]
    · cases hg' with
      | head => exact ⟨c, fun x _ => by
          show md 3 (fm x (pw4 1 (combL c (fun i => pj t (Q i)) k))) = _
          rw [fm_comb]⟩
      | tail _ h3 => exact h2 g' h3

/-- **Sigma_3-SAT against depth-2 MOD_3-XOR circuits: n^2 <= 4 M s^2 r + 2 M n, M = 28 (k + 2).** -/
theorem sig3_mod3 (n W s k : Nat) (hW : n + 4 ≤ 2 ^ W) (Q : Nat → List Nat) (Cs Cb : List G3)
    (hD : ∀ y : List Bool, y.length = (tB W n).length → (xor3 y (Cs ++ Cb) = true ↔ Sig3Lang y))
    (hS : ∀ g, g ∈ Cs → nd g.1) (hs : ∀ g, g ∈ Cs → g.1.length ≤ s) (hG : Gen3 (tB W n).length k Q Cb) :
    n * n ≤ 4 * (28 * (k + 1 + 1)) * (s * s * Cs.length) + 2 * (28 * (k + 1 + 1)) * n := by
  obtain ⟨Cb2, h1, h2⟩ := big_rep W n k Q Cb hG
  have h := LibAccMod3LinG.mod3_gates n s k (fun i => pj (tB W n) (Q i)) (pgL (tB W n) Cs) Cb2
    (fun x hx => by
      rw [xor3_app, h1 x, ← xor3_app, ← pgL_app, ← xor3_fill]
      have hy := hD (fill (getB x) (tB W n)) (len_fill _ _)
      have he : fill (getB x) (tB W n) = encSig3 W (LibAccCoEdCnf.unitX (getB x) n ++ ctr n) := (encB_fill (getB x) n W).symm
      rw [he] at hy
      have hi := lang_iff W _ (wfB (getB x) n W hW)
      have hb := LibAccB2Sig3.sig3_b2 (getB x) n
      rw [he, ← cX_getB x, hx]
      cases e : bit1 (cX (getB x) n) with
      | true => exact hy.2 (hi.2 (hb.2 e))
      | false =>
        cases hv : xor3 (encSig3 W (LibAccCoEdCnf.unitX (getB x) n ++ ctr n)) (Cs ++ Cb) with
        | false => rfl
        | true => rw [← e]; exact (hb.1 (hi.1 (hy.1 hv))).symm)
    (fun g hg => by
      obtain ⟨g0, h0, e⟩ := mem_pgL _ g Cs hg
      rw [e]; exact nd_pj _ (inj_tB W n) g0.1 (hS g0 h0))
    (fun g hg => by
      obtain ⟨g0, h0, e⟩ := mem_pgL _ g Cs hg
      rw [e]; exact Nat.le_trans (len_pj _ g0.1) (hs g0 h0))
    h2
  rw [len_pgL] at h
  exact h

end LibAccSig3Mod3

#print axioms LibAccSig3Mod3.cX_cons
#print axioms LibAccSig3Mod3.cX_getB
#print axioms LibAccSig3Mod3.xor3_app
#print axioms LibAccSig3Mod3.repL
#print axioms LibAccSig3Mod3.pw4_app
#print axioms LibAccSig3Mod3.fm_app
#print axioms LibAccSig3Mod3.fm_rep
#print axioms LibAccSig3Mod3.combL
#print axioms LibAccSig3Mod3.fm_comb
#print axioms LibAccSig3Mod3.csum_add
#print axioms LibAccSig3Mod3.csum_congr'
#print axioms LibAccSig3Mod3.md3_shift
#print axioms LibAccSig3Mod3.rg
#print axioms LibAccSig3Mod3.len_fill
#print axioms LibAccSig3Mod3.tB
#print axioms LibAccSig3Mod3.pgL_app
#print axioms LibAccSig3Mod3.len_pgL
#print axioms LibAccSig3Mod3.mem_pgL
#print axioms LibAccSig3Mod3.big_rep
#print axioms LibAccSig3Mod3.sig3_mod3
