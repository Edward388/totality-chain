/-
  ym/RevPart — T45C-g7c step 6b: reversing the first n link blocks of a configuration of n + p links (the last p
  blocks, the links of the reflection plane, are fixed) does not change the (n + p)-link Haar integral.
    rv_fix       a variable of a block b ≥ n is fixed by the reversal; blocks b ≥ n of m ∘ rv are those of m
    prodB_split  ∏_{b < n + p} = ∏_{b < n} · ∏_{n ≤ b < n + p}
    integN_revP  integN (n + p) (revP B n F) = integN (n + p) F
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.RevBlock

namespace RevPart

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarSwap RevBlock

/-- the blocks b ≥ n are fixed: membership and position -/
theorem rv_fix (B n b : Nat) (hb : n ≤ b) (v : Nat) :
    inB B b (rv B n v) = inB B b v ∧ (inB B b v = true → rv B n v - b * B = v - b * B) := by
  cases B with
  | zero => exact ⟨rfl, fun e => Bool.noConfusion (show false = true from e)⟩
  | succ B' =>
    obtain ⟨c, r, hr, ev⟩ := VarDec.dm_ex (B' + 1) (Nat.succ_pos B') v
    subst ev
    cases Nat.lt_or_ge c n with
    | inl hc =>
      have e : rv (B' + 1) n (c * (B' + 1) + r) = (n - (c + 1)) * (B' + 1) + r := rvA_in _ n 0 c r hc hr
      have f1 : Nat.beq b (n - (c + 1)) = false :=
        SMatLook.beq_f (fun e : b = n - (c + 1) => Nat.lt_irrefl n (Nat.lt_of_le_of_lt hb (e ▸ sub_lt_n n c hc)))
      have f2 : Nat.beq b c = false :=
        SMatLook.beq_f (fun e : b = c => Nat.lt_irrefl n (Nat.lt_of_le_of_lt hb (e ▸ hc)))
      rw [e, inB_dec _ _ _ _ hr, inB_dec _ _ _ _ hr, f1, f2]
      exact ⟨rfl, fun h => Bool.noConfusion (show false = true from h)⟩
    | inr hc =>
      have hv : n * (B' + 1) ≤ c * (B' + 1) + r := Nat.le_trans (mul_le_r _ hc) (Nat.le_add_right _ _)
      have e : rv (B' + 1) n (c * (B' + 1) + r) = c * (B' + 1) + r := rvA_out _ n 0 _ hv
      rw [e]
      exact ⟨rfl, fun _ => rfl⟩

theorem bp_fix (B n b : Nat) (hb : n ≤ b) (m : List Nat) : blockPart B b (m.map (rv B n)) = blockPart B b m :=
  fm_congr (inB B b) (inB B b) (fun v => v - b * B) (fun v => v - b * B) (rv B n)
    (fun v => (rv_fix B n b hb v).1) (fun v h => (rv_fix B n b hb v).2 h) m

/-! ## products -/

theorem prodB_split (f : Nat → Q) : ∀ (n p k : Nat), prodB f k (n + p) = mulQ (prodB f k n) (prodB f (k + n) p)
  | 0, p, k => by
    rw [Nat.zero_add, Nat.add_zero]
    show prodB f k p = ratR.mul ratR.one (prodB f k p)
    lib_ring
  | n + 1, p, k => by
    rw [show n + 1 + p = (n + p) + 1 by lib_nat]
    show mulQ (f k) (prodB f (k + 1) (n + p)) = mulQ (mulQ (f k) (prodB f (k + 1) n)) (prodB f (k + (n + 1)) p)
    rw [prodB_split f n p (k + 1), show k + 1 + n = k + (n + 1) by lib_nat]
    generalize prodB f (k + 1) n = x
    generalize prodB f (k + (n + 1)) p = y
    show ratR.mul (f k) (ratR.mul x y) = ratR.mul (ratR.mul (f k) x) y
    lib_ring

theorem prodB_congr_ge (f g : Nat → Q) : ∀ (p k : Nat), (∀ b, k ≤ b → f b = g b) → prodB f k p = prodB g k p
  | 0, _, _ => rfl
  | p + 1, k, e => by
    show mulQ (f k) (prodB f (k + 1) p) = mulQ (g k) (prodB g (k + 1) p)
    rw [e k (Nat.le_refl k), prodB_congr_ge f g p (k + 1) (fun b hb => e b (Nat.le_of_succ_le hb))]

section
variable (G : GG) (h : MP → Q)

theorem integMono_revP (n p : Nat) (m : List Nat) :
    integMonoN G h (n + p) (m.map (rv (2 * G.N * G.N) n)) = integMonoN G h (n + p) m := by
  unfold integMonoN
  rw [foldr_prodB, foldr_prodB, prodB_split _ n p 0, prodB_split _ n p 0,
    prodB_rev n (fun b => h [(oneQ, blockPart (2 * G.N * G.N) b m)])]
  exact congr (congrArg mulQ (prodB_congr_lt _ _ n (fun b hb => congrArg (fun l => h [(oneQ, l)]) (bp_rev _ n b hb m))))
    (prodB_congr_ge _ _ p (0 + n) (fun b hb => congrArg (fun l => h [(oneQ, l)])
      (bp_fix _ n b (by rw [Nat.zero_add] at hb; exact hb) m)))

/-- **Fubini for the reversal of the first n of n + p link blocks** -/
theorem integN_revP (n p : Nat) : ∀ F : MP, integN G h (n + p) (revP (2 * G.N * G.N) n F) = integN G h (n + p) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (integMonoN G h (n + p) (m.map (rv (2 * G.N * G.N) n)))) (integN G h (n + p) (revP (2 * G.N * G.N) n r)) =
      addQ (mulQ c (integMonoN G h (n + p) m)) (integN G h (n + p) r)
    rw [integMono_revP, integN_revP n p r]

end

end RevPart

#print axioms RevPart.rv_fix
#print axioms RevPart.bp_fix
#print axioms RevPart.prodB_split
#print axioms RevPart.prodB_congr_ge
#print axioms RevPart.integMono_revP
#print axioms RevPart.integN_revP
