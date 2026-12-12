/-
  ym/DupGenS — T45C-g1 step 23 (polynomial model of the duplicated system, part 2): Fubini for the first two links.
  The double first-link integral pp of a polynomial is, term by term, h(block 0) · h(block 1) · (the rest), so
  exchanging the variables of the blocks 0 and 1 does not change it.
    swAB, swM, swX     exchange of the blocks 0 and 1 (no recursion)
    ev_swX             evC (swX X) (τ :: σ :: c) = evC X (σ :: τ :: c)
    pp, pp_cons        the double first-link integral, term by term (definitional)
    fubini2            evC (pp (swX X)) c = evC (pp X) c
    pp_congr           pp respects agreement after the first two links
    integN_two         integN (n+2) X = integN n (pp X)
  Lean 4 core only, no axioms.
-/
import ym.HaarGenJ
import ym.DupGenR

namespace DupGenS

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI

/-- exchange the blocks 0 and 1 (block size 2N²) -/
def swAB (N v : Nat) : Nat := cond (isX N v) (v + 2 * N * N) (cond (Nat.blt v (2 * N * N + 2 * N * N)) (v - 2 * N * N) v)
def swM (N : Nat) (m : List Nat) : List Nat := m.map (swAB N)
def swX (N : Nat) (X : MP) : MP := X.map (fun t => (t.1, swM N t.2))

theorem mid_low {v B : Nat} (e : Nat.blt v B = false) (e2 : Nat.blt v (B + B) = true) : Nat.blt (v - B) B = true := by
  have hle := DupGenR.le_of_blt_false e
  apply Nat.ble_eq_true_of_le
  have h1 : v + 1 ≤ B + B := Nat.le_of_ble_eq_true e2
  have h2 : v - B + 1 + B ≤ B + B := by
    rw [Nat.add_assoc, Nat.add_comm 1 B, ← Nat.add_assoc, DupGenR.sub_add_cancel' hle]; exact h1
  exact DupGenR.le_of_add_le_add_r' B h2

theorem high_low {v B : Nat} (e : Nat.blt v B = false) (e2 : Nat.blt v (B + B) = false) : Nat.blt (v - B) B = false := by
  have hle := DupGenR.le_of_blt_false e
  cases e5 : Nat.blt (v - B) B with
  | false => rfl
  | true =>
    exfalso
    have h1 : v - B + 1 ≤ B := Nat.le_of_ble_eq_true e5
    have h2 : v + 1 ≤ B + B := by
      have := Nat.add_le_add_right h1 B
      rw [Nat.add_assoc, Nat.add_comm 1 B, ← Nat.add_assoc, DupGenR.sub_add_cancel' hle] at this
      exact this
    have t : Nat.blt v (B + B) = true := Nat.ble_eq_true_of_le h2
    rw [e2] at t; exact Bool.noConfusion t

theorem sw_low (N v : Nat) (hx : isX N v = true) : swAB N v = v + 2 * N * N := by
  unfold swAB; rw [hx]; rfl

theorem sw_mid (N v : Nat) (hx : isX N v = false) (h2 : Nat.blt v (2 * N * N + 2 * N * N) = true) :
    swAB N v = v - 2 * N * N := by
  unfold swAB; rw [hx, h2]; rfl

theorem sw_high (N v : Nat) (hx : isX N v = false) (h2 : Nat.blt v (2 * N * N + 2 * N * N) = false) :
    swAB N v = v := by
  unfold swAB; rw [hx, h2]; rfl

theorem isX_up (N v : Nat) : isX N (v + 2 * N * N) = false := HaarGenJ.blt_big v (2 * N * N)

theorem fX_t (N a : Nat) (l : List Nat) (h : isX N a = true) : fX N (a :: l) = a :: fX N l := by
  unfold fX; exact filter_cons_t (p := isX N) l h

theorem fX_f (N a : Nat) (l : List Nat) (h : isX N a = false) : fX N (a :: l) = fX N l := by
  unfold fX; exact filter_cons_f (p := isX N) l h

theorem fN_t (N a : Nat) (l : List Nat) (h : isX N a = true) : fN N (a :: l) = fN N l := by
  unfold fN; exact filter_cons_f (p := fun v => !isX N v) l (show (!isX N a) = false by rw [h]; rfl)

theorem fN_f (N a : Nat) (l : List Nat) (h : isX N a = false) : fN N (a :: l) = a :: fN N l := by
  unfold fN; exact filter_cons_t (p := fun v => !isX N v) l (show (!isX N a) = true by rw [h]; rfl)

theorem shiftM_cons (B a : Nat) (l : List Nat) : shiftM B (a :: l) = (a - B) :: shiftM B l := rfl

theorem swM_cons (N a : Nat) (l : List Nat) : swM N (a :: l) = swAB N a :: swM N l := rfl

/-- block 0 of the exchanged monomial = block 1 of the monomial -/
theorem list_a (N : Nat) : ∀ m : List Nat, fX N (swM N m) = fX N (shiftM (2 * N * N) (fN N m))
  | [] => rfl
  | v :: m => by
    have ih := list_a N m
    rw [swM_cons]
    cases hx : isX N v with
    | true =>
      rw [sw_low N v hx, fX_f N _ _ (isX_up N v), fN_t N v m hx]; exact ih
    | false =>
      cases h2 : Nat.blt v (2 * N * N + 2 * N * N) with
      | true =>
        have hm : isX N (v - 2 * N * N) = true := mid_low hx h2
        rw [sw_mid N v hx h2, fX_t N _ _ hm, fN_f N v m hx, shiftM_cons, fX_t N _ _ hm, ih]
      | false =>
        have hm : isX N (v - 2 * N * N) = false := high_low hx h2
        rw [sw_high N v hx h2, fX_f N _ _ hx, fN_f N v m hx, shiftM_cons, fX_f N _ _ hm]; exact ih

/-- block 1 of the exchanged monomial = block 0 of the monomial -/
theorem list_b (N : Nat) : ∀ m : List Nat, fX N (shiftM (2 * N * N) (fN N (swM N m))) = fX N m
  | [] => rfl
  | v :: m => by
    have ih := list_b N m
    rw [swM_cons]
    cases hx : isX N v with
    | true =>
      rw [sw_low N v hx, fN_f N _ _ (isX_up N v), shiftM_cons, LibNatSub.add_sub_r,
        fX_t N v (shiftM (2 * N * N) (fN N (swM N m))) hx, fX_t N v m hx, ih]
    | false =>
      cases h2 : Nat.blt v (2 * N * N + 2 * N * N) with
      | true =>
        have hm : isX N (v - 2 * N * N) = true := mid_low hx h2
        rw [sw_mid N v hx h2, fN_t N _ _ hm, fX_f N v m hx]; exact ih
      | false =>
        have hm : isX N (v - 2 * N * N) = false := high_low hx h2
        rw [sw_high N v hx h2, fN_f N v _ hx, shiftM_cons, fX_f N _ _ hm, fX_f N v m hx]; exact ih

/-- the rest beyond the first two blocks is unchanged -/
theorem list_c (N : Nat) : ∀ m : List Nat,
    fN N (shiftM (2 * N * N) (fN N (swM N m))) = fN N (shiftM (2 * N * N) (fN N m))
  | [] => rfl
  | v :: m => by
    have ih := list_c N m
    rw [swM_cons]
    cases hx : isX N v with
    | true =>
      rw [sw_low N v hx, fN_f N _ _ (isX_up N v), shiftM_cons, LibNatSub.add_sub_r,
        fN_t N v (shiftM (2 * N * N) (fN N (swM N m))) hx, fN_t N v m hx]; exact ih
    | false =>
      cases h2 : Nat.blt v (2 * N * N + 2 * N * N) with
      | true =>
        have hm : isX N (v - 2 * N * N) = true := mid_low hx h2
        rw [sw_mid N v hx h2, fN_t N _ _ hm, fN_f N v m hx, shiftM_cons, fN_t N _ _ hm]; exact ih
      | false =>
        have hm : isX N (v - 2 * N * N) = false := high_low hx h2
        rw [sw_high N v hx h2, fN_f N v (swM N m) hx, fN_f N v m hx, shiftM_cons _ v (fN N (swM N m)), shiftM_cons _ v (fN N m),
          fN_f N _ (shiftM (2 * N * N) (fN N (swM N m))) hm, fN_f N _ (shiftM (2 * N * N) (fN N m)) hm, ih]

/-! ## values -/

theorem evMono_map (ρ : Nat → Q) (g : Nat → Nat) : ∀ m : List Nat, evMono ρ (m.map g) = evMono (fun v => ρ (g v)) m
  | [] => rfl
  | v :: m => congrArg (mulQ (ρ (g v))) (evMono_map ρ g m)

theorem evP_map (ρ : Nat → Q) (g : Nat → Nat) : ∀ X : MP,
    evP ρ (X.map (fun t => (t.1, t.2.map g))) = evP (fun v => ρ (g v)) X
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ (m.map g))) (evP ρ (r.map (fun t => (t.1, t.2.map g)))) = _
    rw [evMono_map, evP_map ρ g r]
    rfl

theorem val_swAB (N : Nat) (τ σ : Nat → Q) (c : List (Nat → Q)) (v : Nat) :
    valOf (2 * N * N) (τ :: σ :: c) (swAB N v) = valOf (2 * N * N) (σ :: τ :: c) v := by
  cases hx : isX N v with
  | true =>
    rw [sw_low N v hx, DupGenR.val_skip, DupGenR.val_low _ _ _ v hx, DupGenR.val_low _ _ _ v hx]
  | false =>
    cases h2 : Nat.blt v (2 * N * N + 2 * N * N) with
    | true =>
      have hm : isX N (v - 2 * N * N) = true := mid_low hx h2
      rw [sw_mid N v hx h2, DupGenR.val_low _ _ _ _ hm, DupGenR.val_high _ _ _ v hx, DupGenR.val_low _ _ _ _ hm]
    | false =>
      have hm : isX N (v - 2 * N * N) = false := high_low hx h2
      rw [sw_high N v hx h2, DupGenR.val_high _ _ _ v hx, DupGenR.val_high _ _ _ _ hm, DupGenR.val_high _ _ _ v hx,
        DupGenR.val_high _ _ _ _ hm]

/-- **the exchange of the first two blocks evaluates at the exchanged configuration** -/
theorem ev_swX (N : Nat) (X : MP) (τ σ : Nat → Q) (c : List (Nat → Q)) :
    evC N (swX N X) (τ :: σ :: c) = evC N X (σ :: τ :: c) := by
  show evP _ (X.map (fun t => (t.1, t.2.map (swAB N)))) = _
  rw [evP_map]
  exact evP_ext (val_swAB N τ σ c) X

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the double first-link integral -/
def pp (X : MP) : MP := partC G h (partC G h X)

theorem pp_cons (k : Q) (m : List Nat) (r : MP) (c : List (Nat → Q)) :
    evC G.N (pp G h ((k, m) :: r)) c =
      addQ (mulQ (mulQ (mulQ k (h [(oneQ, fX G.N m)])) (h [(oneQ, fX G.N (shiftM (2 * G.N * G.N) (fN G.N m)))]))
        (evMono (valOf (2 * G.N * G.N) c) (shiftM (2 * G.N * G.N) (fN G.N (shiftM (2 * G.N * G.N) (fN G.N m))))))
        (evC G.N (pp G h r) c) := rfl

/-- **Fubini for the first two links** -/
theorem fubini2 (c : List (Nat → Q)) : ∀ X : MP, evC G.N (pp G h (swX G.N X)) c = evC G.N (pp G h X) c
  | [] => rfl
  | (k, m) :: r => by
    rw [show swX G.N ((k, m) :: r) = (k, swM G.N m) :: swX G.N r from rfl, pp_cons, pp_cons, list_a, list_b, list_c,
      fubini2 c r]
    generalize h [(oneQ, fX G.N (shiftM (2 * G.N * G.N) (fN G.N m)))] = a
    generalize h [(oneQ, fX G.N m)] = b
    show ratR.add (ratR.mul (ratR.mul (ratR.mul k a) b) _) _ = ratR.add (ratR.mul (ratR.mul (ratR.mul k b) a) _) _
    lib_ring

include hh in
/-- **pp respects agreement after the first two links** -/
theorem pp_congr (X Y : MP) (c c' : List (Nat → Q))
    (e : ∀ τ σ : Nat → Q, evC G.N X (τ :: σ :: c) = evC G.N Y (τ :: σ :: c')) :
    evC G.N (pp G h X) c = evC G.N (pp G h Y) c' := by
  show evC G.N (partC G h (partC G h X)) c = evC G.N (partC G h (partC G h Y)) c'
  rw [ev_partC G h hh, ev_partC G h hh]
  exact hh.congr _ _ (specH_only _ _ _) (specH_only _ _ _) (fun σ => by
    rw [spec_ev, spec_ev, ev_partC G h hh, ev_partC G h hh]
    exact hh.congr _ _ (specH_only _ _ _) (specH_only _ _ _) (fun τ => by
      rw [spec_ev, spec_ev]; exact e τ σ))

/-- two links peeled off -/
theorem integN_two (n : Nat) (X : MP) : integN G h (n + 1 + 1) X = integN G h n (pp G h X) := by
  rw [integN_succ, integN_succ]
  rfl

end

end DupGenS

#print axioms DupGenS.list_a
#print axioms DupGenS.list_b
#print axioms DupGenS.list_c
#print axioms DupGenS.ev_swX
#print axioms DupGenS.fubini2
#print axioms DupGenS.pp_congr
#print axioms DupGenS.integN_two
