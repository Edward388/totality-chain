/-
  lib/acc/AccBinLen.lean — T46 shared library, P vs NP cell 5' (combination C3b of work/PNP_MAG.md): the exact length of
  the binary encoding of the non-distinctness CNF. With n = (K+1)·r input bits and index width W,
    len_enc   |encCnfB W (phi K r ++ unitX x n)| = 1 + 2·(C + n) + (2 + 2W)·(4(K+1) + 12(K+1)r + 4r + n)
  where C = |phi K r| = 2 + (K+1) + 4(K+1)r + 2r: the length is O(n·W), i.e. O(n log n) for W = ⌈log₂(n+5)⌉.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBinCnf

namespace LibAccBinLen
open LibAccNechSep LibAccNechCount LibAccNechED LibAccCoEdCnf LibAccBinCnf

def litN {α : Type} : List (List α) → Nat
  | [] => 0
  | c :: f => c.length + litN f

theorem litN_app {α : Type} : ∀ f g : List (List α), litN (f ++ g) = litN f + litN g
  | [], _ => (Nat.zero_add _).symm
  | c :: f, g => by
    show c.length + litN (f ++ g) = c.length + litN f + litN g
    rw [litN_app f g]; generalize c.length = a; generalize litN f = b; generalize litN g = d; lib_nat

theorem litN_join {α β : Type} (F : β → List (List α)) (c : Nat) (hF : ∀ a, litN (F a) = c) :
    ∀ l : List β, litN (joinL (LibAccMcsp.mapB F l)) = c * l.length
  | [] => rfl
  | a :: l => by
    show litN (F a ++ joinL (LibAccMcsp.mapB F l)) = c * (l.length + 1)
    rw [litN_app, hF a, litN_join F c hF l]; generalize l.length = n; lib_nat

theorem litN_map {α β : Type} (F : β → List α) (c : Nat) (hF : ∀ a, (F a).length = c) :
    ∀ l : List β, litN (LibAccMcsp.mapB F l) = c * l.length
  | [] => rfl
  | a :: l => by
    show (F a).length + litN (LibAccMcsp.mapB F l) = c * (l.length + 1)
    rw [hF a, litN_map F c hF l]; generalize l.length = n; lib_nat

theorem litN_cl4 (K r tg sel : Nat) : litN (cl4 K r tg sel) = 6 * r * (K + 1) := by
  show litN (joinL (LibAccMcsp.mapB _ (rng (K + 1)))) = _
  rw [litN_join _ (6 * r) (fun i => by rw [litN_join _ 6 (fun t => rfl), len_rng]), len_rng]

theorem litN_phi (K r : Nat) : litN (phi K r) = 4 * (K + 1) + 12 * (K + 1) * r + 4 * r := by
  show (cl1 K).length + ((cl2 K).length + litN (cl3 K ++ (cl4 K r 3 1 ++ (cl4 K r 4 2 ++ cl6 r)))) = _
  rw [litN_app, litN_app, litN_app, litN_cl4, litN_cl4]
  have h1 : (cl1 K).length = K + 1 := by show (LibAccMcsp.mapB _ (rng (K + 1))).length = _; rw [len_map, len_rng]
  have h2 : (cl2 K).length = K + 1 := by show (LibAccMcsp.mapB _ (rng (K + 1))).length = _; rw [len_map, len_rng]
  have h3 : litN (cl3 K) = 2 * (K + 1) := by show litN (LibAccMcsp.mapB _ (rng (K + 1))) = _; rw [litN_map _ 2 (fun i => rfl), len_rng]
  have h6 : litN (cl6 r) = 4 * r := by show litN (joinL (LibAccMcsp.mapB _ (rng r))) = _; rw [litN_join _ 4 (fun t => rfl), len_rng]
  rw [h1, h2, h3, h6]
  generalize K + 1 = a; lib_nat

theorem sum_lenCl (W : Nat) : ∀ f : List (List TLit), sumL (lenCl W) f = 2 * f.length + (2 + 2 * W) * litN f
  | [] => rfl
  | c :: f => by
    show 2 + c.length * (2 + 2 * W) + sumL (lenCl W) f = 2 * (f.length + 1) + (2 + 2 * W) * (c.length + litN f)
    rw [sum_lenCl W f]
    generalize c.length = a; generalize f.length = b; generalize litN f = d; generalize 2 + 2 * W = e; lib_nat

theorem litN_mapmap {α β : Type} (g : α → β) : ∀ f : List (List α), litN (LibAccMcsp.mapB (LibAccMcsp.mapB g) f) = litN f
  | [] => rfl
  | c :: f => by
    show (LibAccMcsp.mapB g c).length + litN (LibAccMcsp.mapB (LibAccMcsp.mapB g) f) = c.length + litN f
    rw [len_map, litN_mapmap g f]

/-- **Binary length of the co-ED SAT instance.** -/
theorem len_enc (x : Nat → Bool) (K r W n : Nat) :
    (encCnfB W (phi K r ++ unitX x n)).length =
      1 + 2 * ((phi K r).length + n) + (2 + 2 * W) * (4 * (K + 1) + 12 * (K + 1) * r + 4 * r + n) := by
  rw [enc_fill, fill, len_map, len_tmpl, sum_lenCl]
  have hl : (tmplF K r n).length = (phi K r).length + n := by
    show (LibAccMcsp.mapB _ (phi K r) ++ LibAccMcsp.mapB _ (rng n)).length = _
    rw [lenApp, len_map, len_map, len_rng]
  have hc : litN (tmplF K r n) = 4 * (K + 1) + 12 * (K + 1) * r + 4 * r + n := by
    show litN (LibAccMcsp.mapB (LibAccMcsp.mapB cLit) (phi K r) ++ LibAccMcsp.mapB _ (rng n)) = _
    rw [litN_app, litN_mapmap, litN_phi, litN_map _ 1 (fun p => rfl), len_rng]
    generalize 4 * (K + 1) + 12 * (K + 1) * r + 4 * r = a; lib_nat
  rw [hl, hc]
  generalize 2 * ((phi K r).length + n) = a; generalize (2 + 2 * W) * (4 * (K + 1) + 12 * (K + 1) * r + 4 * r + n) = b
  lib_nat

end LibAccBinLen

#print axioms LibAccBinLen.litN_app
#print axioms LibAccBinLen.litN_join
#print axioms LibAccBinLen.litN_map
#print axioms LibAccBinLen.litN_cl4
#print axioms LibAccBinLen.litN_phi
#print axioms LibAccBinLen.sum_lenCl
#print axioms LibAccBinLen.litN_mapmap
#print axioms LibAccBinLen.len_enc
