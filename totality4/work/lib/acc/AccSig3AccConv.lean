/-
  lib/acc/AccSig3AccConv.lean — T46 shared library, P vs NP cell 5' (round 56a): the SYM∘AND count for Sig3Lang
  through the Beigel–Tarui conversion of AccConvModel. Every formula of window 5's ACC0 model (moduli ≤ M, depth ≤ d,
  szA + fanA ≤ s) deciding Sig3Lang at the template length (n bits) becomes h(#true terms) with terms of ≤ Km = Km n M d s
  variables and ≤ 2^Km terms; AccSig3Sym.sig3_sym then gives
      w·K·(K + 1) ≤ Km·2^Km + (Km + 1)·(K + 1)                                      (sig3_acc_conv)
  With Km = (log s)^{O(1)} the left side ≈ m² forces only Km ≥ (2 − o(1))·log m, i.e. log s ≥ (log m)^{Ω(1)}: the
  conversion loss (the other side of W17) swallows the quadratic count.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Sym
import lib.acc.AccConvModel
import lib.acc.AccNofInAccD

namespace LibAccSig3AccConv
open Found.Pnp815 LibAccMagNof LibAccSymAndNech LibAccConvModel LibAccNofGoal LibAccNechED LibAccBinCnf LibAccSig3Bin

theorem fanT_of (k : Nat) : ∀ Ts : List (List Nat), AllLen k Ts → FanT k Ts
  | [], _ => trivial
  | _ :: Ts, h => ⟨h.1, fanT_of k Ts h.2⟩

theorem rd_cut (n : Nat) (y : Nat → Bool) : rdF y n = rdF (cut n y) n :=
  rdF_congr n y (cut n y) (fun t ht => (LibAccNofInAccD.cut_lt n y t ht).symm)

theorem pos2 : ∀ k : Nat, 0 < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by show 0 < 2 ^ k * 2; exact Nat.mul_pos (pos2 k) (by decide)

theorem lt_pow2 : ∀ k : Nat, 2 ^ k < 2 ^ (k + 1)
  | k => by
    show 2 ^ k < 2 ^ k * 2
    have h : 0 < 2 ^ k := pos2 k
    rw [Nat.mul_two]; exact Nat.lt_add_of_pos_right h

/-- **Sig3Lang through the conversion.** -/
theorem sig3_acc_conv (K w u W' M d s : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u)
    (hW' : (K + 1) * (w + u) + 7 ≤ 2 ^ W') (hM : 2 ≤ M) (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true)) (c : AccM M d) (hs : sizeM c ≤ s)
    (hc : ∀ y, evM c y = L (rdF y (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u)))).length)) :
    w * K * (K + 1) ≤ Km (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u)))).length M d s *
        2 ^ Km (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u)))).length M d s +
      (Km (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u)))).length M d s + 1) * (K + 1) := by
  generalize hn : (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u)))).length = n at hc ⊢
  match conv_model n M d hM (fun y => L (rdF y n)) (fun y => congrArg L (rd_cut n y)) s c hs hc with
  | ⟨h, Ts, hk, hl, hF⟩ =>
    have hW : Ts.length < 2 ^ (Km n M d s + 1) := Nat.lt_of_le_of_lt hl (lt_pow2 _)
    have hb := LibAccSig3Sym.sig3_sym K w u W' (Km n M d s) (Km n M d s + 1) hw hu hW' L hL h Ts
      (fanT_of _ Ts hk) hW (fun y => by rw [hn]; exact hF y)
    exact Nat.le_trans hb (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)

end LibAccSig3AccConv

#print axioms LibAccSig3AccConv.fanT_of
#print axioms LibAccSig3AccConv.rd_cut
#print axioms LibAccSig3AccConv.pos2
#print axioms LibAccSig3AccConv.lt_pow2
#print axioms LibAccSig3AccConv.sig3_acc_conv
