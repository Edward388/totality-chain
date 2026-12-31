/-
  T330 piece 3486. found/Pnp3486 -- chain 3, step 18t-11h-20x(c5d-11b): the value bound of the depth term.
  The slot-count term tFT (Pnp3050) is 3 times depthT of a product; depthT B (Pnp3048) runs B steps of a state
  ((done, j), (p, B)) that doubles p until p reaches B + 1. Along the run j <= k after k steps, p <= 2B + 2 and the last
  field stays B (inv_iter, from inv_step: a doubling step only happens when p < B + 1, ble_false). So with M at least
  (2B + 2) + (2B + 2) every number met by the step term is at most M (vb_stepS) and every state has code at most stc M
  (st_code, from the pair code bound pc); the depth term then has VB W (vb_depthT).
    * ble_false, Inv, inv_step, inv_stepS, inv_iter, pc, stc (Pnp3189.leH reused), st_code, vb_stepS, vb_depthT.
  CIC dependence: none.
-/
import found.Pnp3048
import found.Pnp3002
import found.Pnp3448
import found.Pnp3404
import found.Pnp3189
import lib.Semi
namespace Found.Pnp3486
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT den_add bleT)
open Found.Pnp2999 (cvN_le cvB_le)
open Found.Pnp3001 (VB)
open Found.Pnp3048 (SD ST stepD iterS stepT stepN depthT nrec_iterS)
open Found.Pnp3404 (cl cr)

theorem ble_false : forall a b : Nat, Nat.ble a b = false -> Nat.lt b a
  | 0, _, h => Bool.noConfusion h
  | a + 1, 0, _ => Nat.succ_pos a
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false a b h)

def Inv (B k : Nat) (s : SD) : Prop := s.2.2 = B /\ s.2.1 <= B + B + 2 /\ s.1.2 <= k

theorem inv_step (B k : Nat) : forall (b : Bool) (j p B0 : Nat), Inv B k ((b, j), (p, B0)) ->
    Inv B (k + 1) (stepD ((b, j), (p, B0)))
  | true, _, _, _, h => ⟨h.1, h.2.1, Nat.le_succ_of_le h.2.2⟩
  | false, j, p, B0, h => by
    show Inv B (k + 1) (bite ((true, j), (p, B0)) ((false, j + 1), (p + p, B0)) (Nat.ble (B0 + 1) p))
    cases hb : Nat.ble (B0 + 1) p
    · have hl : p <= B0 := Nat.le_of_lt_succ (ble_false (B0 + 1) p hb)
      have hB : B0 = B := h.1
      rw [hB] at hl
      exact ⟨h.1, Nat.le_trans (Nat.add_le_add hl hl) (Nat.le_add_right _ 2), Nat.succ_le_succ h.2.2⟩
    · exact ⟨h.1, h.2.1, Nat.le_succ_of_le h.2.2⟩

theorem inv_stepS (B k : Nat) : forall s : SD, Inv B k s -> Inv B (k + 1) (stepD s)
  | ((b, j), (p, B0)), h => inv_step B k b j p B0 h

theorem inv_iter (B : Nat) : forall k : Nat, Inv B k (iterS k ((false, 0), (1, B)))
  | 0 => ⟨rfl, Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 (B + B)), Nat.le_refl 0⟩
  | k + 1 => inv_stepS B k _ (inv_iter B k)

theorem pc (a b : Ty) (x : Ty.D a) (y : Ty.D b) (cx cy : Nat) (hx : (cV (vc a x)).length <= cx)
    (hy : (cV (vc b y)).length <= cy) : (cV (vc (.prod a b) (x, y))).length <= cx + cx + 2 + cy := by
  show (Found.Pnp4.enc (cV (vc a x)) (cV (vc b y))).length <= _
  rw [Found.Owf140.enc_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hx hx) 2) hy

def stc (M : Nat) : Nat :=
  (8 + 8 + 2 + (6 * M + 2)) + (8 + 8 + 2 + (6 * M + 2)) + 2 + ((6 * M + 2) + (6 * M + 2) + 2 + (6 * M + 2))

theorem bj_code (M : Nat) (b : Bool) (j : Nat) (hj : j <= M) :
    (cV (vc (.prod .bool .nat) ((b, j) : Bool × Nat))).length <= 8 + 8 + 2 + (6 * M + 2) :=
  pc .bool .nat b j 8 (6 * M + 2) (cvB_le b) (cvN_le j M hj)

theorem pB_code (M p B0 : Nat) (hp : p <= M) (hB : B0 <= M) :
    (cV (vc (.prod .nat .nat) ((p, B0) : Nat × Nat))).length <= (6 * M + 2) + (6 * M + 2) + 2 + (6 * M + 2) :=
  pc .nat .nat p B0 _ _ (cvN_le p M hp) (cvN_le B0 M hB)

theorem st_code (M : Nat) (b : Bool) (j p B0 : Nat) (hj : j <= M) (hp : p <= M) (hB : B0 <= M) :
    (cV (vc ST (((b, j), (p, B0)) : SD))).length <= stc M :=
  pc (.prod .bool .nat) (.prod .nat .nat) (b, j) (p, B0) _ _ (bj_code M b j hj) (pB_code M p B0 hp hB)

section
variable {H : List Ty}

/-- **the value bound of one step of the depth run.** -/
theorem vb_stepS (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hS : stc M <= W) (e : Env H)
    (b : Bool) (j p B0 : Nat) (hj : j <= M) (hp : p <= M) (hB : B0 <= M) (hj1 : j + 1 <= M) (hB1 : B0 + 1 <= M)
    (hpp : p + p <= M) : VB W (stepT (H := H)) (.cons (t := ST) (((b, j), (p, B0)) : SD) e) := by
  have hs := Nat.le_trans (st_code M b j p B0 hj hp hB) hS
  have hbj : forall b' : Bool, (cV (vc (.prod .bool .nat) ((b', j) : Bool × Nat))).length <= W := fun b' =>
    Nat.le_trans (Nat.le_trans (bj_code M b' j hj) (Found.Pnp3189.leH _ _)) hS
  have hpB := Nat.le_trans (Nat.le_trans (pB_code M p B0 hp hB) (Nat.le_add_left _ _)) hS
  have nC : forall x : Nat, x <= M -> (cV (vc .nat x)).length <= W := fun x hx => Nat.le_trans (cvN_le x M hx) hM
  have hX : VB W (Tm.fst (Tm.snd (Tm.var (G := ST :: H) .z))) (.cons (t := ST) (((b, j), (p, B0)) : SD) e) :=
    ⟨nC p hp, hpB, hs⟩
  have hadd : (cV (vc .nat (den (addT (Tm.fst (Tm.snd (Tm.var (G := ST :: H) .z))) (Tm.fst (Tm.snd (Tm.var .z))))
      (.cons (t := ST) (((b, j), (p, B0)) : SD) e)))).length <= 6 * M + 2 := by
    rw [den_add]; exact cvN_le _ M hpp
  have hout : (cV (vc ST (((false, j + 1), (den (addT (Tm.fst (Tm.snd (Tm.var (G := ST :: H) .z))) (Tm.fst (Tm.snd (Tm.var .z))))
      (.cons (t := ST) (((b, j), (p, B0)) : SD) e), B0)) : SD))).length <= W :=
    Nat.le_trans (pc (.prod .bool .nat) (.prod .nat .nat) _ _ _ _ (bj_code M false (j + 1) hj1)
      (pc .nat .nat _ B0 _ _ hadd (cvN_le B0 M hB))) hS
  refine Found.Pnp3448.vb_ite W _ _ _ _ ⟨Nat.le_trans (cvB_le b) h8, hbj b, hs⟩ hs
    (Found.Pnp3448.vb_ite W _ _ _ _ ?_ ?_ ?_)
  · exact Found.Pnp3002.vb_ble M W h8 hM _ _ _ ⟨nC (B0 + 1) hB1, nC B0 hB, hpB, hs⟩ hX hB1
  · exact ⟨Nat.le_trans (st_code M true j p B0 hj hp hB) hS, ⟨hbj true, Nat.le_trans (cvB_le true) h8, nC j hj, hbj b, hs⟩,
      hpB, hs⟩
  · exact ⟨hout, ⟨Nat.le_trans (Nat.le_trans (bj_code M false (j + 1) hj1) (Found.Pnp3189.leH _ _)) hS, Nat.le_trans (cvB_le false) h8, ⟨nC (j + 1) hj1, nC j hj, hbj b, hs⟩⟩,
      ⟨Nat.le_trans (Nat.le_trans (pc .nat .nat _ B0 _ _ hadd (cvN_le B0 M hB)) (Nat.le_add_left _ _)) hS,
       Found.Pnp3002.vb_add M W hM _ _ _ hX hX hpp, nC B0 hB, hpB, hs⟩⟩
end

theorem e_b1 (B : Nat) : B + B + 2 = (B + 1) + (B + 1) := by lib_nat

section
variable {G : List Ty}

/-- **the value bound of the depth term.** -/
theorem vb_depthT (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hS : stc M <= W) (Bt : Tm G .nat) (r : Env G)
    (hB : VB W Bt r) (B : Nat) (hBe : den Bt r = B) (hBM : (B + B + 2) + (B + B + 2) <= M) : VB W (depthT Bt) r := by
  have h2 : B + B + 2 <= M := Nat.le_trans (Nat.le_add_right _ _) hBM
  have hb1 : B + 1 <= M := Nat.le_trans (by rw [e_b1]; exact Nat.le_add_right _ _) h2
  have hbM : B <= M := Nat.le_trans (Nat.le_succ _) hb1
  have eI := nrec_iterS (G := G) r ((false, 0), (1, den Bt r))
  have stI : forall k, k <= B -> (cV (vc ST (iterS k ((false, 0), (1, B))))).length <= W := by
    intro k hk
    have hI := inv_iter B k
    revert hI
    generalize iterS k ((false, 0), (1, B)) = s
    intro hI
    match s, hI with
    | ((b, j), (p, B0)), ⟨e1, e2, e3⟩ =>
      have e1' : B0 = B := e1
      rw [e1']
      exact Nat.le_trans (st_code M b j p B (Nat.le_trans e3 (Nat.le_trans hk hbM)) (Nat.le_trans e2 h2) hbM) hS
  have hnat : (cV (vc ST (den (Tm.natrec Bt (Tm.pair (Tm.pair .ff .zero) (Tm.pair (.succ .zero) Bt)) (stepN (G := G))) r))).length <= W := by
    exact Eq.mpr (congrArg (fun x : SD => (cV (vc ST x)).length <= W) (eI (den Bt r)))
      (by rw [hBe]; exact stI _ (Nat.le_refl _))
  have nC : forall x : Nat, x <= M -> (cV (vc .nat x)).length <= W := fun x hx => Nat.le_trans (cvN_le x M hx) hM
  have h0 : (cV (vc ST (((false, 0), (1, den Bt r)) : SD))).length <= W := by
    rw [hBe]; exact stI 0 (Nat.zero_le _)
  have hpB0 : (cV (vc (.prod .nat .nat) ((1, den Bt r) : Nat × Nat))).length <= W := by
    rw [hBe]
    exact Nat.le_trans (Nat.le_trans (pB_code M 1 B (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hb1) hbM)
        (Nat.le_add_left _ _)) hS
  refine ⟨Nat.le_trans (cr _) (Nat.le_trans (cl _) hnat), Nat.le_trans (cl _) hnat, hnat, hB,
    ⟨h0, ⟨Nat.le_trans (Nat.le_trans (bj_code M false 0 (Nat.zero_le M)) (Found.Pnp3189.leH _ _)) hS,
      Nat.le_trans (cvB_le false) h8, nC 0 (Nat.zero_le M)⟩,
      ⟨hpB0, ⟨nC 1 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hb1), nC 0 (Nat.zero_le M)⟩, hB⟩⟩,
    fun j hj => ?_⟩
  refine Eq.mpr (congrArg (fun x : SD => VB W (stepT (H := .nat :: G)) (.cons (t := ST) x (.cons (t := .nat) j r))) (eI j)) ?_
  rw [hBe]
  have hj' : j < B := hBe ▸ hj
  have hI := inv_iter B j
  revert hI
  generalize iterS j ((false, 0), (1, B)) = s
  intro hI
  match s, hI with
  | ((b, j0), (p, B0)), ⟨e1, e2, e3⟩ =>
    have e1' : B0 = B := e1
    rw [e1']
    have hj1 : j0 + 1 <= M := Nat.le_trans (Nat.succ_le_succ e3) (Nat.le_trans hj' hbM)
    exact vb_stepS W M h8 hM hS _ b j0 p B (Nat.le_trans (Nat.le_succ _) hj1) (Nat.le_trans e2 h2) hbM hj1 hb1
      (Nat.le_trans (Nat.add_le_add e2 e2) hBM)
end

end Found.Pnp3486

#print axioms Found.Pnp3486.ble_false
#print axioms Found.Pnp3486.inv_step
#print axioms Found.Pnp3486.inv_stepS
#print axioms Found.Pnp3486.inv_iter
#print axioms Found.Pnp3486.pc
#print axioms Found.Pnp3486.bj_code
#print axioms Found.Pnp3486.pB_code
#print axioms Found.Pnp3486.st_code
#print axioms Found.Pnp3486.vb_stepS
#print axioms Found.Pnp3486.e_b1
#print axioms Found.Pnp3486.vb_depthT
