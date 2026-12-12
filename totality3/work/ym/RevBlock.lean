/-
  ym/RevBlock — T45C-g7c step 2 (Fubini for the reflection of n links): reversing the order of the first n blocks of
  variables of the polynomial model (block b ↔ block n − (b+1), same position inside the block) does not change the
  n-link Haar integral integN n.  Generalises ym/HaarSwap (n = 2).
    rvA, rv          the reversal of the blocks, defined by recursion on n (no division)
    rv_in, rv_out    rv (c·B + r) = (n − (c+1))·B + r for c < n, r < B; rv v = v for v ≥ n·B
    bp_rev           block b of (m ∘ rv) = block n − (b+1) of m, for b < n
    prodB_rev        ∏_{b<n} f b = ∏_{b<n} f (n − (b+1))
    integN_rev       integN n (revP F) = integN n F
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.HaarSwap
import ym.VarDec
import lib.NatSub

namespace RevBlock

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarSwap

theorem sne (m : Nat) : m + 1 ≠ 0 := fun e => Nat.noConfusion e

/-! ## arithmetic -/

theorem sss (n : Nat) : ∀ k : Nat, (n + 1) - (k + 1) = n - k
  | 0 => rfl
  | k + 1 => by
    show Nat.pred ((n + 1) - (k + 1)) = Nat.pred (n - k)
    rw [sss n k]

theorem beq_rfl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_rfl n

theorem and_f (x : Bool) : (x && false) = false := by cases x <;> rfl

theorem mul_le_r {a b : Nat} (B : Nat) (h : a ≤ b) : a * B ≤ b * B := by
  obtain ⟨d, rfl⟩ := LibNatSub.le_ex h
  have e : (a + d) * B = a * B + d * B := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem lt_add_r {B r : Nat} (x : Nat) (h : r < B) : x + r < x + B := Nat.add_le_add_left h x

/-- the half-lemma of the reflection of indices -/
theorem refl_half (n b c : Nat) (hc : c < n) (e : b = n - (c + 1)) : n - (b + 1) = c := by
  have h1 : (c + 1) + (n - (c + 1)) = n := LibNatSub.add_sub_of_le hc
  rw [← e] at h1
  rw [← h1]
  have h2 : c + 1 + b = c + (b + 1) := by lib_nat
  rw [h2, LibNatSub.add_sub_r]

theorem refl_beq (n b c : Nat) (hb : b < n) (hc : c < n) : Nat.beq b (n - (c + 1)) = Nat.beq (n - (b + 1)) c := by
  cases e1 : Nat.beq b (n - (c + 1)) with
  | true =>
    rw [refl_half n b c hc (SMatLook.beq_t e1), beq_rfl]
  | false =>
    cases e2 : Nat.beq (n - (b + 1)) c with
    | false => rfl
    | true =>
      have e3 := refl_half n c b hb (SMatLook.beq_t e2).symm
      rw [e3, beq_rfl] at e1
      exact Bool.noConfusion e1

theorem sub_lt_n (n b : Nat) (hb : b < n) : n - (b + 1) < n :=
  LibNatSub.sub_lt_self' (Nat.succ_pos b) hb

/-! ## blocks -/

/-- the membership of w in the block b of size B -/
def inB (B b w : Nat) : Bool := Nat.ble (b * B) w && Nat.blt w ((b + 1) * B)

theorem inB_dec (B b c r : Nat) (hr : r < B) : inB B b (c * B + r) = Nat.beq b c := by
  cases Nat.lt_or_ge b c with
  | inl hlt =>
    have h1 : (b + 1) * B ≤ c * B + r := Nat.le_trans (mul_le_r B hlt) (Nat.le_add_right _ _)
    show (Nat.ble (b * B) (c * B + r) && Nat.blt (c * B + r) ((b + 1) * B)) = _
    rw [blt_f h1, and_f, SMatLook.beq_f (Nat.ne_of_lt hlt)]
  | inr hge =>
    cases Nat.lt_or_ge c b with
    | inl hlt =>
      have h1 : c * B + r < b * B := by
        have h2 : c * B + r < (c + 1) * B := by rw [succ_mul']; exact lt_add_r _ hr
        exact Nat.lt_of_lt_of_le h2 (mul_le_r B hlt)
      show (Nat.ble (b * B) (c * B + r) && Nat.blt (c * B + r) ((b + 1) * B)) = _
      rw [ble_f h1, SMatLook.beq_f (fun e : b = c => Nat.lt_irrefl c (e ▸ hlt))]
      all_goals rfl
    | inr hle =>
      have e : b = c := Nat.le_antisymm hle hge
      subst e
      have h2 : b * B + r < (b + 1) * B := by rw [succ_mul']; exact lt_add_r _ hr
      show (Nat.ble (b * B) (b * B + r) && Nat.blt (b * B + r) ((b + 1) * B)) = _
      rw [ble_t (Nat.le_add_right _ _), blt_t h2, beq_rfl]
      all_goals rfl

/-! ## the reversal of the blocks -/

def rvA (B : Nat) : Nat → Nat → Nat → Nat
  | 0, off, v => v + off
  | n + 1, off, v => cond (Nat.blt v B) (n * B + v) (rvA B n (off + B) (v - B))

def rv (B n v : Nat) : Nat := rvA B n 0 v

theorem rvA_in (B : Nat) : ∀ (n off c r : Nat), c < n → r < B → rvA B n off (c * B + r) = (n - (c + 1)) * B + r
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | n + 1, off, 0, r, _, hr => by
    show cond (Nat.blt (0 * B + r) B) (n * B + (0 * B + r)) (rvA B n (off + B) (0 * B + r - B)) = _
    rw [Nat.zero_mul, Nat.zero_add, blt_t hr]
    all_goals rfl
  | n + 1, off, c + 1, r, hc, hr => by
    have e1 : (c + 1) * B + r = (c * B + r) + B := by rw [succ_mul']; lib_nat
    have hB : B ≤ (c + 1) * B + r := by rw [e1]; exact Nat.le_add_left _ _
    show cond (Nat.blt ((c + 1) * B + r) B) _ (rvA B n (off + B) ((c + 1) * B + r - B)) = _
    rw [blt_f hB]
    show rvA B n (off + B) ((c + 1) * B + r - B) = _
    rw [e1, LibNatSub.add_sub_r, rvA_in B n (off + B) c r (Nat.le_of_succ_le_succ hc) hr, sss n (c + 1)]

theorem rvA_out (B : Nat) : ∀ (n off v : Nat), n * B ≤ v → rvA B n off v = v + off
  | 0, _, _, _ => rfl
  | n + 1, off, v, hv => by
    have h1 : n * B + B ≤ v := by rw [← succ_mul']; exact hv
    have hB : B ≤ v := Nat.le_trans (Nat.le_add_left B (n * B)) h1
    show cond (Nat.blt v B) _ (rvA B n (off + B) (v - B)) = _
    rw [blt_f hB]
    show rvA B n (off + B) (v - B) = _
    rw [rvA_out B n (off + B) (v - B) (LibNatSub.le_sub_of_add_le h1)]
    have hv2 := LibNatSub.sub_add hB
    generalize v - B = w at hv2 ⊢
    rw [← hv2]
    lib_nat

/-- the two facts on one variable used for the blocks -/
theorem rv_pt (B n b : Nat) (hb : b < n) (v : Nat) :
    inB B b (rv B n v) = inB B (n - (b + 1)) v ∧
      (inB B (n - (b + 1)) v = true → rv B n v - b * B = v - (n - (b + 1)) * B) := by
  cases B with
  | zero => exact ⟨rfl, fun e => Bool.noConfusion (show false = true from e)⟩
  | succ B' =>
    obtain ⟨c, r, hr, ev⟩ := VarDec.dm_ex (B' + 1) (Nat.succ_pos B') v
    subst ev
    cases Nat.lt_or_ge c n with
    | inl hc =>
      have e : rv (B' + 1) n (c * (B' + 1) + r) = (n - (c + 1)) * (B' + 1) + r := rvA_in _ n 0 c r hc hr
      rw [e, inB_dec _ _ _ _ hr, inB_dec _ _ _ _ hr, refl_beq n b c hb hc]
      refine ⟨rfl, fun h1 => ?_⟩
      have e2 : n - (b + 1) = c := SMatLook.beq_t h1
      have e3 : n - (c + 1) = b := refl_half n c b hb e2.symm
      rw [e3, e2, LibNatSub.add_sub_l, LibNatSub.add_sub_l]
    | inr hc =>
      have hv : n * (B' + 1) ≤ c * (B' + 1) + r := Nat.le_trans (mul_le_r _ hc) (Nat.le_add_right _ _)
      have e : rv (B' + 1) n (c * (B' + 1) + r) = c * (B' + 1) + r := rvA_out _ n 0 _ hv
      have f1 : Nat.beq b c = false := SMatLook.beq_f (fun e : b = c => Nat.lt_irrefl n (Nat.lt_of_le_of_lt hc (e ▸ hb)))
      have f2 : Nat.beq (n - (b + 1)) c = false :=
        SMatLook.beq_f (fun e : n - (b + 1) = c => Nat.lt_irrefl n (Nat.lt_of_le_of_lt hc (e ▸ sub_lt_n n b hb)))
      rw [e, inB_dec _ _ _ _ hr, inB_dec _ _ _ _ hr, f1, f2]
      exact ⟨rfl, fun h => Bool.noConfusion (show false = true from h)⟩

theorem fm_congr (P P' : Nat → Bool) (g g' f : Nat → Nat) (hP : ∀ v, P (f v) = P' v)
    (hg : ∀ v, P' v = true → g (f v) = g' v) : ∀ m : List Nat, ((m.map f).filter P).map g = (m.filter P').map g'
  | [] => rfl
  | a :: m => by
    cases e : P' a with
    | true =>
      show (List.filter P (f a :: m.map f)).map g = _
      rw [filter_cons_t (p := P) _ ((hP a).trans e), filter_cons_t (p := P') _ e]
      show g (f a) :: _ = g' a :: _
      rw [hg a e, fm_congr P P' g g' f hP hg m]
    | false =>
      show (List.filter P (f a :: m.map f)).map g = _
      rw [filter_cons_f (p := P) _ ((hP a).trans e), filter_cons_f (p := P') _ e]
      exact fm_congr P P' g g' f hP hg m

/-- **block b of the reversed monomial is the block n − (b+1) of the monomial** -/
theorem bp_rev (B n b : Nat) (hb : b < n) (m : List Nat) :
    blockPart B b (m.map (rv B n)) = blockPart B (n - (b + 1)) m :=
  fm_congr (inB B b) (inB B (n - (b + 1))) (fun v => v - b * B) (fun v => v - (n - (b + 1)) * B) (rv B n)
    (fun v => (rv_pt B n b hb v).1) (fun v h => (rv_pt B n b hb v).2 h) m

/-! ## products -/

theorem prodB_congr_lt (f g : Nat → Q) : ∀ n, (∀ b, b < n → f b = g b) → prodB f 0 n = prodB g 0 n
  | 0, _ => rfl
  | n + 1, e => by
    rw [prodB_snoc, prodB_snoc, prodB_congr_lt f g n (fun b hb => e b (Nat.le_succ_of_le hb)), Nat.zero_add,
      e n (Nat.lt_succ_self n)]

theorem prodB_rev : ∀ (n : Nat) (f : Nat → Q), prodB f 0 n = prodB (fun b => f (n - (b + 1))) 0 n
  | 0, _ => rfl
  | n + 1, f => by
    rw [prodB_snoc, Nat.zero_add]
    show _ = mulQ (f n) (prodB (fun b => f ((n + 1) - (b + 1))) (0 + 1) n)
    rw [prodB_shift]
    have e : prodB (fun b => f ((n + 1) - (b + 1 + 1))) 0 n = prodB f 0 n := by
      rw [prodB_rev n f]
      exact prodB_congr _ _ (fun b => by show f ((n + 1) - (b + 1 + 1)) = f (n - (b + 1)); rw [sss n (b + 1)]) n 0
    show _ = mulQ (f n) (prodB (fun b => f ((n + 1) - (b + 1 + 1))) 0 n)
    rw [e]
    generalize prodB f 0 n = x
    show ratR.mul x (f n) = ratR.mul (f n) x
    lib_ring

/-! ## the integral -/

def revP (B n : Nat) (F : MP) : MP := F.map (fun t => (t.1, t.2.map (rv B n)))

theorem ev_revP (ρ : Nat → Q) (B n : Nat) : ∀ F : MP, evP ρ (revP B n F) = evP (fun v => ρ (rv B n v)) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ (m.map (rv B n)))) (evP ρ (revP B n r)) = addQ (mulQ c (evMono (fun v => ρ (rv B n v)) m)) _
    rw [evMono_map, ev_revP ρ B n r]

section
variable (G : GG) (h : MP → Q)

theorem integMono_rev (n : Nat) (m : List Nat) :
    integMonoN G h n (m.map (rv (2 * G.N * G.N) n)) = integMonoN G h n m := by
  unfold integMonoN
  rw [foldr_prodB, foldr_prodB, prodB_rev n (fun b => h [(oneQ, blockPart (2 * G.N * G.N) b m)])]
  exact prodB_congr_lt _ _ n (fun b hb => congrArg (fun l => h [(oneQ, l)]) (bp_rev _ n b hb m))

/-- **Fubini for the reflection of n links: reversing the blocks does not change the integral** -/
theorem integN_rev (n : Nat) : ∀ F : MP, integN G h n (revP (2 * G.N * G.N) n F) = integN G h n F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (integMonoN G h n (m.map (rv (2 * G.N * G.N) n)))) (integN G h n (revP (2 * G.N * G.N) n r)) =
      addQ (mulQ c (integMonoN G h n m)) (integN G h n r)
    rw [integMono_rev, integN_rev n r]

end

end RevBlock

#print axioms RevBlock.sss
#print axioms RevBlock.refl_beq
#print axioms RevBlock.inB_dec
#print axioms RevBlock.rvA_in
#print axioms RevBlock.rvA_out
#print axioms RevBlock.rv_pt
#print axioms RevBlock.bp_rev
#print axioms RevBlock.prodB_rev
#print axioms RevBlock.ev_revP
#print axioms RevBlock.integN_rev
