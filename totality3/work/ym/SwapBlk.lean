/-
  ym/SwapBlk — T45C-g7c step 8b: exchanging two link blocks a < b (the variables of link a move to link b and
  back, same position inside the block) does not change the n-link Haar integral, for b < n.  The lattice
  reflection of a site plane is a product of such disjoint exchanges (lower link ↔ upper link) followed by the
  conjugation of the time-like links (StarBlk), in the native link order of the lattice.
    tau, tau_tau    the transposition of the block indices a, b (an involution)
    sw_dec          sw (d·B + r) = tau d · B + r            (r < B)
    sw_pt, bp_sw    block c of (m ∘ sw) = block (tau c) of m
    prodB_swap      ∏_{c<n} f (tau c) = ∏_{c<n} f c          (a < b < n)
    integN_swapP    integN n (swapP F) = integN n F
  Lean 4 core only, no axioms.
-/
import ym.RevPart

namespace SwapBlk

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP RevBlock RevPart

/-- the transposition of a and b -/
def tau (a b c : Nat) : Nat := cond (Nat.beq a c) b (cond (Nat.beq b c) a c)

theorem tau_id (a b c : Nat) (ha : a ≠ c) (hb : b ≠ c) : tau a b c = c := by
  unfold tau; rw [SMatLook.beq_f ha, SMatLook.beq_f hb]; rfl

theorem tau_a (a b : Nat) : tau a b a = b := by
  unfold tau; rw [beq_rfl]; rfl

theorem tau_b (a b : Nat) (hab : a ≠ b) : tau a b b = a := by
  unfold tau; rw [SMatLook.beq_f hab, beq_rfl]; rfl

theorem tau_tau (a b : Nat) (hab : a ≠ b) (x : Nat) : tau a b (tau a b x) = x := by
  cases e1 : Nat.beq a x with
  | true =>
    have e : a = x := SMatLook.beq_t e1
    rw [← e, tau_a, tau_b a b hab]
  | false =>
    cases e2 : Nat.beq b x with
    | true =>
      have e : b = x := SMatLook.beq_t e2
      rw [← e, tau_b a b hab, tau_a]
    | false =>
      have h1 : a ≠ x := fun e => by rw [e, beq_rfl] at e1; exact Bool.noConfusion e1
      have h2 : b ≠ x := fun e => by rw [e, beq_rfl] at e2; exact Bool.noConfusion e2
      rw [tau_id a b x h1 h2, tau_id a b x h1 h2]

theorem tau_beq (a b : Nat) (hab : a ≠ b) (c d : Nat) : Nat.beq c (tau a b d) = Nat.beq (tau a b c) d := by
  cases e1 : Nat.beq c (tau a b d) with
  | true =>
    have e : c = tau a b d := SMatLook.beq_t e1
    rw [e, tau_tau a b hab, beq_rfl]
  | false =>
    cases e2 : Nat.beq (tau a b c) d with
    | false => rfl
    | true =>
      have e : tau a b c = d := SMatLook.beq_t e2
      rw [← e, tau_tau a b hab, beq_rfl] at e1
      exact Bool.noConfusion e1

/-! ## the exchange of the variables -/

/-- block a ↦ block b, block b ↦ block a, other variables fixed -/
def sw (B a b v : Nat) : Nat := cond (inB B a v) (v - a * B + b * B) (cond (inB B b v) (v - b * B + a * B) v)

theorem sw_dec (B a b d r : Nat) (hab : a ≠ b) (hr : r < B) : sw B a b (d * B + r) = tau a b d * B + r := by
  unfold sw
  rw [inB_dec B a d r hr, inB_dec B b d r hr]
  cases e1 : Nat.beq a d with
  | true =>
    have e : a = d := SMatLook.beq_t e1
    rw [← e, tau_a]
    show a * B + r - a * B + b * B = b * B + r
    rw [LibNatSub.add_sub_l, Nat.add_comm]
  | false =>
    cases e2 : Nat.beq b d with
    | true =>
      have e : b = d := SMatLook.beq_t e2
      rw [← e, tau_b a b hab]
      show b * B + r - b * B + a * B = a * B + r
      rw [LibNatSub.add_sub_l, Nat.add_comm]
    | false =>
      have h1 : a ≠ d := fun e => by rw [e, beq_rfl] at e1; exact Bool.noConfusion e1
      have h2 : b ≠ d := fun e => by rw [e, beq_rfl] at e2; exact Bool.noConfusion e2
      rw [tau_id a b d h1 h2]
      rfl

theorem sw_pt (B a b c : Nat) (hab : a ≠ b) (v : Nat) :
    inB B c (sw B a b v) = inB B (tau a b c) v ∧
      (inB B (tau a b c) v = true → sw B a b v - c * B = v - tau a b c * B) := by
  cases B with
  | zero => exact ⟨rfl, fun e => Bool.noConfusion (show false = true from e)⟩
  | succ B' =>
    obtain ⟨d, r, hr, ev⟩ := VarDec.dm_ex (B' + 1) (Nat.succ_pos B') v
    subst ev
    rw [sw_dec _ a b d r hab hr, inB_dec _ _ _ _ hr, inB_dec _ _ _ _ hr, tau_beq a b hab c d]
    refine ⟨rfl, fun h1 => ?_⟩
    have e2 : tau a b c = d := SMatLook.beq_t h1
    have e3 : tau a b d = c := by rw [← e2, tau_tau a b hab]
    rw [e3, e2, LibNatSub.add_sub_l, LibNatSub.add_sub_l]

/-- **block c of the exchanged monomial is block (tau c) of the monomial** -/
theorem bp_sw (B a b c : Nat) (hab : a ≠ b) (m : List Nat) :
    blockPart B c (m.map (sw B a b)) = blockPart B (tau a b c) m :=
  fm_congr (inB B c) (inB B (tau a b c)) (fun v => v - c * B) (fun v => v - tau a b c * B) (sw B a b)
    (fun v => (sw_pt B a b c hab v).1) (fun v h => (sw_pt B a b c hab v).2 h) m

/-! ## products -/

theorem prodB5 (f : Nat → Q) (k a d e : Nat) :
    prodB f k (a + (1 + (d + (1 + e)))) =
      mulQ (prodB f k a) (mulQ (f (k + a)) (mulQ (prodB f (k + a + 1) d) (mulQ (f (k + a + 1 + d)) (prodB f (k + a + 1 + d + 1) e)))) := by
  rw [prodB_split f a _ k, prodB_split f 1 _ (k + a), prodB_split f d _ (k + a + 1), prodB_split f 1 _ (k + a + 1 + d)]
  show mulQ (prodB f k a) (mulQ (mulQ (f (k + a)) oneQ) (mulQ (prodB f (k + a + 1) d)
      (mulQ (mulQ (f (k + a + 1 + d)) oneQ) (prodB f (k + a + 1 + d + 1) e)))) = _
  generalize prodB f k a = x1
  generalize f (k + a) = x2
  generalize prodB f (k + a + 1) d = x3
  generalize f (k + a + 1 + d) = x4
  generalize prodB f (k + a + 1 + d + 1) e = x5
  show ratR.mul x1 (ratR.mul (ratR.mul x2 ratR.one) (ratR.mul x3 (ratR.mul (ratR.mul x4 ratR.one) x5))) =
    ratR.mul x1 (ratR.mul x2 (ratR.mul x3 (ratR.mul x4 x5)))
  lib_ring

theorem prodB_rng (f g : Nat → Q) : ∀ (p k : Nat), (∀ c, k ≤ c → c < k + p → f c = g c) → prodB f k p = prodB g k p
  | 0, _, _ => rfl
  | p + 1, k, e => by
    show mulQ (f k) (prodB f (k + 1) p) = mulQ (g k) (prodB g (k + 1) p)
    rw [e k (Nat.le_refl k) (Nat.add_lt_add_left (Nat.succ_pos p) k),
      prodB_rng f g p (k + 1) (fun c h1 h2 => e c (Nat.le_of_succ_le h1)
        (by rw [show k + (p + 1) = k + 1 + p by lib_nat]; exact h2))]

theorem ne_of_lt'' {x y : Nat} (h : x < y) : x ≠ y := fun e => Nat.lt_irrefl y (e ▸ h)

/-- **a transposition of the factors does not change the product** -/
theorem prodB_swap (f : Nat → Q) (a b n : Nat) (hab : a < b) (hbn : b < n) :
    prodB (fun c => f (tau a b c)) 0 n = prodB f 0 n := by
  obtain ⟨d, ed⟩ := LibNatSub.le_ex (show a + 1 ≤ b from hab)
  obtain ⟨e, ee⟩ := LibNatSub.le_ex (show b + 1 ≤ n from hbn)
  have hne : a ≠ b := ne_of_lt'' hab
  have en : n = a + (1 + (d + (1 + e))) := by rw [ee, ed]; lib_nat
  rw [en, prodB5, prodB5, Nat.zero_add]
  have q1 : prodB (fun c => f (tau a b c)) 0 a = prodB f 0 a :=
    prodB_rng _ _ a 0 (fun c _ h2 => by
      have hc : c < a := by rw [Nat.zero_add] at h2; exact h2
      show f (tau a b c) = f c
      rw [tau_id a b c (ne_of_lt'' hc).symm (ne_of_lt'' (Nat.lt_trans hc hab)).symm])
  have q3 : prodB (fun c => f (tau a b c)) (a + 1) d = prodB f (a + 1) d :=
    prodB_rng _ _ d (a + 1) (fun c h1 h2 => by
      have hb' : c < b := by rw [ed]; exact h2
      show f (tau a b c) = f c
      rw [tau_id a b c (ne_of_lt'' (show a < c from h1)) (ne_of_lt'' hb').symm])
  have q5 : prodB (fun c => f (tau a b c)) (a + 1 + d + 1) e = prodB f (a + 1 + d + 1) e :=
    prodB_rng _ _ e (a + 1 + d + 1) (fun c h1 _ => by
      have hb' : b < c := by rw [ed]; exact h1
      show f (tau a b c) = f c
      rw [tau_id a b c (ne_of_lt'' (Nat.lt_trans hab hb')) (ne_of_lt'' hb')])
  have q2 : f (tau a b a) = f (a + 1 + d) := by rw [tau_a, ed]
  have q4 : f (tau a b (a + 1 + d)) = f a := by rw [← ed, tau_b a b hne]
  show mulQ (prodB (fun c => f (tau a b c)) 0 a) (mulQ (f (tau a b a)) (mulQ (prodB (fun c => f (tau a b c)) (a + 1) d)
      (mulQ (f (tau a b (a + 1 + d))) (prodB (fun c => f (tau a b c)) (a + 1 + d + 1) e)))) = _
  rw [q1, q2, q3, q4, q5]
  generalize prodB f 0 a = x1
  generalize f (a + 1 + d) = x2
  generalize prodB f (a + 1) d = x3
  generalize f a = x4
  generalize prodB f (a + 1 + d + 1) e = x5
  show ratR.mul x1 (ratR.mul x2 (ratR.mul x3 (ratR.mul x4 x5))) = ratR.mul x1 (ratR.mul x4 (ratR.mul x3 (ratR.mul x2 x5)))
  lib_ring

/-! ## the integral -/

def swapP (B a b : Nat) (F : MP) : MP := F.map (fun t => (t.1, t.2.map (sw B a b)))

theorem ev_swapP (ρ : Nat → Q) (B a b : Nat) : ∀ F : MP, evP ρ (swapP B a b F) = evP (fun v => ρ (sw B a b v)) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ (m.map (sw B a b)))) (evP ρ (swapP B a b r)) =
      addQ (mulQ c (evMono (fun v => ρ (sw B a b v)) m)) _
    rw [HaarSwap.evMono_map, ev_swapP ρ B a b r]

section
variable (G : GG) (h : MP → Q)

theorem integMono_swap (n a b : Nat) (hab : a < b) (hbn : b < n) (m : List Nat) :
    integMonoN G h n (m.map (sw (2 * G.N * G.N) a b)) = integMonoN G h n m := by
  unfold integMonoN
  rw [foldr_prodB, foldr_prodB, ← prodB_swap (fun c => h [(oneQ, blockPart (2 * G.N * G.N) c m)]) a b n hab hbn]
  exact prodB_congr _ _ (fun c => congrArg (fun l => h [(oneQ, l)]) (bp_sw _ a b c (ne_of_lt'' hab) m)) n 0

/-- **Fubini for the exchange of two links** -/
theorem integN_swapP (n a b : Nat) (hab : a < b) (hbn : b < n) :
    ∀ F : MP, integN G h n (swapP (2 * G.N * G.N) a b F) = integN G h n F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (integMonoN G h n (m.map (sw (2 * G.N * G.N) a b)))) (integN G h n (swapP (2 * G.N * G.N) a b r)) =
      addQ (mulQ c (integMonoN G h n m)) (integN G h n r)
    rw [integMono_swap G h n a b hab hbn, integN_swapP n a b hab hbn r]

end

end SwapBlk

#print axioms SwapBlk.tau_tau
#print axioms SwapBlk.tau_beq
#print axioms SwapBlk.sw_dec
#print axioms SwapBlk.sw_pt
#print axioms SwapBlk.bp_sw
#print axioms SwapBlk.prodB5
#print axioms SwapBlk.prodB_rng
#print axioms SwapBlk.prodB_swap
#print axioms SwapBlk.ev_swapP
#print axioms SwapBlk.integN_swapP
