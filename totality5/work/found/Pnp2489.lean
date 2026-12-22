/-
  T330 piece 2489. found/Pnp2489 -- W37 tool (z), step 8: inner product against formulas with bottom AND / OR gates of
  any fan-in.
  Walls avoided: W46 (exact; restrictions are projections, junta lists are exact), and the bottom layer of W43: the
  class CB has bottom AND / OR gates of literals of ANY fan-in, then NOT, MOD_3 of any fan-in and AND / OR above them
  (fan-in counted by the bound). The middle layers of W43 (large AND / OR / MOD_2 over non-literals) stay.
  bndC c f is the character bound of Pnp2471 with every bottom gate costing c. If f computes IP_m and
    |gatesOf f| * 5^m * 2^b + 9^m * 3^q < 5^m * 3^q * 2^b   (a + b = m),
  then 4^(a+1) <= bndC (4^(q+q)) f + 2 (ip_bottom): a good pair restriction (Pnp2486) kills or narrows every bottom
  gate, the restricted formula is a formula over exact atoms of length <= 4^(2q) (Pnp2488) computing IP on the alive
  pairs up to a constant (Pnp2482), and Pnp2475 bounds it.
    * CB, CBL, toAB, toABL, resB, resBL, bndC, sBC, pBC, qBC, gatesOf, gatesL, GoodB, GoodBL, to_res, ev_resB, vg_res,
      bnd_res, good_of, cnt_gates, ip_xor_rank, dbl_mono, pow2_mono, ip_bottom.
  CIC dependence: none.
-/
import found.Pnp2488
import found.Pnp2471
import lib.Semi
namespace Found.Pnp2489
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA anyA)
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2468 (chiF emb)
open Found.Pnp2469 (E sumF scale)
open Found.Pnp2471 (CG CGL toAG toAGL VG VGL repG bndG sBG pBG qBG repG_len repG_ok)
open Found.Pnp2475 (dbl ipB tab_ip ip_rank tab_pm)
open Found.Pnp2478 (tv)
open Found.Pnp2482 (tau alive cnst ip_tau)
open Found.Pnp2483 (RR)
open Found.Pnp2485 (cnt4 nd atN)
open Found.Pnp2486 (Gate badG good_rho)
open Found.Pnp2487 (Lt Tl Aand Aor cnt_and cnt_or4)
open Found.Pnp2488 (gateAF sg atomR atomR_ok atomR_len Ak ev_res)
open LibAccMcsp (Mem)

mutual
/-- Formulas with bottom AND (true) / OR (false) gates of literals of any fan-in. -/
inductive CB where
  | gate : Bool -> List Lt -> CB
  | neg : CB -> CB
  | mod3 : CBL -> CB
  | and : CBL -> CB
  | or : CBL -> CB
inductive CBL where
  | nil : CBL
  | cons : CB -> CBL -> CBL
end

mutual
def toAB : CB -> AF
  | .gate k L => gateAF k L
  | .neg f => .neg (toAB f)
  | .mod3 l => .modG 3 (toABL l)
  | .and l => .andG (toABL l)
  | .or l => .orG (toABL l)
def toABL : CBL -> AFL
  | .nil => .nil
  | .cons f l => .cons (toAB f) (toABL l)
end

mutual
def resB (rs : RR) : CB -> CG
  | .gate k L => .atom (LibAccCompose.substA (sg rs) (gateAF k L)) (atomR rs k L)
  | .neg f => .neg (resB rs f)
  | .mod3 l => .mod3 (resBL rs l)
  | .and l => .and (resBL rs l)
  | .or l => .or (resBL rs l)
def resBL (rs : RR) : CBL -> CGL
  | .nil => .nil
  | .cons f l => .cons (resB rs f) (resBL rs l)
end

mutual
def bndC (c : Nat) : CB -> Nat
  | .gate _ _ => c
  | .neg f => bndC c f + 1
  | .mod3 l => sBC c l * sBC c l
  | .and l => pBC c l
  | .or l => qBC c l + 1
def sBC (c : Nat) : CBL -> Nat
  | .nil => 0
  | .cons f l => bndC c f + sBC c l
def pBC (c : Nat) : CBL -> Nat
  | .nil => 1
  | .cons f l => bndC c f * pBC c l
def qBC (c : Nat) : CBL -> Nat
  | .nil => 1
  | .cons f l => (bndC c f + 1) * qBC c l
end

mutual
def gatesOf : CB -> List Gate
  | .gate k L => [(Tl L, Ak k L)]
  | .neg f => gatesOf f
  | .mod3 l => gatesL l
  | .and l => gatesL l
  | .or l => gatesL l
def gatesL : CBL -> List Gate
  | .nil => []
  | .cons f l => gatesOf f ++ gatesL l
end

mutual
def GoodB (rs : RR) (q : Nat) : CB -> Prop
  | .gate k L => (nd (Ak k L) rs && Nat.ble q (atN (Tl L) rs)) = false
  | .neg f => GoodB rs q f
  | .mod3 l => GoodBL rs q l
  | .and l => GoodBL rs q l
  | .or l => GoodBL rs q l
def GoodBL (rs : RR) (q : Nat) : CBL -> Prop
  | .nil => True
  | .cons f l => GoodB rs q f /\ GoodBL rs q l
end

mutual
theorem to_res (rs : RR) : forall f : CB, toAG (resB rs f) = LibAccCompose.substA (sg rs) (toAB f)
  | .gate _ _ => rfl
  | .neg f => by show AF.neg (toAG (resB rs f)) = AF.neg (LibAccCompose.substA (sg rs) (toAB f)); rw [to_res rs f]
  | .mod3 l => by show AF.modG 3 (toAGL (resBL rs l)) = AF.modG 3 (LibAccCompose.substL (sg rs) (toABL l)); rw [to_resL rs l]
  | .and l => by show AF.andG (toAGL (resBL rs l)) = AF.andG (LibAccCompose.substL (sg rs) (toABL l)); rw [to_resL rs l]
  | .or l => by show AF.orG (toAGL (resBL rs l)) = AF.orG (LibAccCompose.substL (sg rs) (toABL l)); rw [to_resL rs l]
theorem to_resL (rs : RR) : forall l : CBL, toAGL (resBL rs l) = LibAccCompose.substL (sg rs) (toABL l)
  | .nil => rfl
  | .cons f l => by
    show AFL.cons (toAG (resB rs f)) (toAGL (resBL rs l)) =
      AFL.cons (LibAccCompose.substA (sg rs) (toAB f)) (LibAccCompose.substL (sg rs) (toABL l))
    rw [to_res rs f, to_resL rs l]
end

theorem ev_resB (rs : RR) (y : Nat -> Bool) (f : CB) :
    evA y (toAG (resB rs f)) = evA (fun i => tv y (tau rs i)) (toAB f) := by
  rw [to_res, ev_res]

mutual
theorem vg_res (rs : RR) : forall f : CB, VG (dbl (alive rs)) (resB rs f)
  | .gate k L => fun y => atomR_ok rs k L y
  | .neg f => vg_res rs f
  | .mod3 l => vg_resL rs l
  | .and l => vg_resL rs l
  | .or l => vg_resL rs l
theorem vg_resL (rs : RR) : forall l : CBL, VGL (dbl (alive rs)) (resBL rs l)
  | .nil => True.intro
  | .cons f l => ⟨vg_res rs f, vg_resL rs l⟩
end

mutual
theorem bnd_res (rs : RR) (q : Nat) : forall f : CB, GoodB rs q f -> bndG (resB rs f) <= bndC (4 ^ (q + q)) f
  | .gate k L, h => atomR_len rs k L q h
  | .neg f, h => Nat.succ_le_succ (bnd_res rs q f h)
  | .mod3 l, h => Nat.mul_le_mul (sB_res rs q l h) (sB_res rs q l h)
  | .and l, h => pB_res rs q l h
  | .or l, h => Nat.succ_le_succ (qB_res rs q l h)
theorem sB_res (rs : RR) (q : Nat) : forall l : CBL, GoodBL rs q l -> sBG (resBL rs l) <= sBC (4 ^ (q + q)) l
  | .nil, _ => Nat.le_refl 0
  | .cons f l, h => Nat.add_le_add (bnd_res rs q f h.1) (sB_res rs q l h.2)
theorem pB_res (rs : RR) (q : Nat) : forall l : CBL, GoodBL rs q l -> pBG (resBL rs l) <= pBC (4 ^ (q + q)) l
  | .nil, _ => Nat.le_refl 1
  | .cons f l, h => Nat.mul_le_mul (bnd_res rs q f h.1) (pB_res rs q l h.2)
theorem qB_res (rs : RR) (q : Nat) : forall l : CBL, GoodBL rs q l -> qBG (resBL rs l) <= qBC (4 ^ (q + q)) l
  | .nil, _ => Nat.le_refl 1
  | .cons f l, h => Nat.mul_le_mul (Nat.succ_le_succ (bnd_res rs q f h.1)) (qB_res rs q l h.2)
end

mutual
theorem good_of (rs : RR) (q : Nat) : forall f : CB, (forall g, Mem g (gatesOf f) -> badG q g rs = false) -> GoodB rs q f
  | .gate k L, h => h (Tl L, Ak k L) (Or.inl rfl)
  | .neg f, h => good_of rs q f h
  | .mod3 l, h => good_ofL rs q l h
  | .and l, h => good_ofL rs q l h
  | .or l, h => good_ofL rs q l h
theorem good_ofL (rs : RR) (q : Nat) : forall l : CBL, (forall g, Mem g (gatesL l) -> badG q g rs = false) -> GoodBL rs q l
  | .nil, _ => True.intro
  | .cons f l, h => ⟨good_of rs q f (fun g hg => h g (Found.Pnp2487.mem_app_l g _ _ hg)),
      good_ofL rs q l (fun g hg => h g (Found.Pnp2487.mem_app_r g _ _ hg))⟩
end

mutual
theorem cnt_gates : forall f : CB, forall g, Mem g (gatesOf f) -> forall j, g.1 j = true -> cnt4 (g.2 j) <= 2
  | .gate k L, g, hg, j, hj => by
    match hg with
    | Or.inl e =>
      rw [e] at hj; rw [e]
      cases k
      · exact cnt_or4 L j hj
      · exact cnt_and L j hj
    | Or.inr hh => exact nomatch hh
  | .neg f, g, hg, j, hj => cnt_gates f g hg j hj
  | .mod3 l, g, hg, j, hj => cnt_gatesL l g hg j hj
  | .and l, g, hg, j, hj => cnt_gatesL l g hg j hj
  | .or l, g, hg, j, hj => cnt_gatesL l g hg j hj
theorem cnt_gatesL : forall l : CBL, forall g, Mem g (gatesL l) -> forall j, g.1 j = true -> cnt4 (g.2 j) <= 2
  | .nil, _, hg, _, _ => nomatch hg
  | .cons f l, g, hg, j, hj => match Found.Pnp2483.mem_app g _ _ hg with
    | Or.inl h1 => cnt_gates f g h1 j hj
    | Or.inr h2 => cnt_gatesL l g h2 j hj
end

/-- IP up to a constant needs 4^k - 2 characters. -/
theorem ip_xor_rank (k : Nat) (c : Bool) (Ls : List (Prod Z3 (Nat -> Bool)))
    (h1 : forall y : Nat -> Bool, emb (xor c (ipB k y)) = sumF (dbl k) Ls y) : 2 ^ dbl k <= Ls.length + 2 := by
  cases c with
  | false =>
    have h2 : forall y : Nat -> Bool, emb (ipB k y) = sumF (dbl k) Ls y := fun y => by
      rw [← h1 y]; generalize ipB k y = t; cases t <;> rfl
    have e := tab_pm (dbl k) _ (fun y => ipB k y) h2
    rw [tab_ip] at e
    have r := ip_rank k _ e.symm
    have l1 : ((a1, E) :: Ls).length = Ls.length + 1 := rfl
    rw [l1] at r
    exact Nat.le_trans r (Nat.le_succ _)
  | true =>
    have h2 : forall y : Nat -> Bool, emb (ipB k y) = sumF (dbl k) ((a1, E) :: scale a2 Ls) y := fun y => by
      have q := h1 y
      show emb (ipB k y) = zadd (zmul a1 (chiF (dbl k) E y)) (sumF (dbl k) (scale a2 Ls) y)
      rw [Found.Pnp2469.chiE, Found.Pnp2469.sumF_scale, ← q]
      generalize ipB k y = t; cases t <;> rfl
    have e := tab_pm (dbl k) _ (fun y => ipB k y) h2
    rw [tab_ip] at e
    have r := ip_rank k _ e.symm
    have l1 : ((a1, E) :: (a1, E) :: scale a2 Ls).length = Ls.length + 2 := by
      show (scale a2 Ls).length + 1 + 1 = _; rw [Found.Pnp2469.len_scale]
    rw [l1] at r
    exact r

theorem dbl_mono (a b : Nat) (h : a <= b) : dbl a <= dbl b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ 2)

theorem pow2_mono (a b : Nat) (h : a <= b) : 2 ^ a <= 2 ^ b := Nat.pow_le_pow_right (Nat.succ_pos 1) h

/-- **Inner product against formulas with bottom AND / OR gates of any fan-in.** -/
theorem ip_bottom (m q a b : Nat) (hab : a + b = m) (f : CB) (hf : forall x, evA x (toAB f) = ipB m x)
    (hc : (gatesOf f).length * 5 ^ m * 2 ^ b + 9 ^ m * 3 ^ q < 5 ^ m * 3 ^ q * 2 ^ b) :
    2 ^ dbl (a + 1) <= bndC (4 ^ (q + q)) f + 2 :=
  match good_rho m q a b hab (gatesOf f) (cnt_gates f) hc with
  | ⟨rs, hl, ha, hg⟩ => by
    have hgood := good_of rs q f hg
    have h1 : forall y : Nat -> Bool, emb (xor (cnst rs) (ipB (alive rs) y)) =
        sumF (dbl (alive rs)) (repG (resB rs f)) y := by
      intro y
      rw [← ip_tau rs y, hl, ← hf, ← ev_resB rs y f]
      exact repG_ok (dbl (alive rs)) y (resB rs f) (vg_res rs f)
    have r := ip_xor_rank (alive rs) (cnst rs) _ h1
    have r2 : (repG (resB rs f)).length + 2 <= bndC (4 ^ (q + q)) f + 2 :=
      Nat.add_le_add_right (Nat.le_trans (repG_len _) (bnd_res rs q f hgood)) 2
    exact Nat.le_trans (pow2_mono _ _ (dbl_mono _ _ ha)) (Nat.le_trans r r2)

end Found.Pnp2489

#print axioms Found.Pnp2489.to_res
#print axioms Found.Pnp2489.to_resL
#print axioms Found.Pnp2489.ev_resB
#print axioms Found.Pnp2489.vg_res
#print axioms Found.Pnp2489.vg_resL
#print axioms Found.Pnp2489.bnd_res
#print axioms Found.Pnp2489.sB_res
#print axioms Found.Pnp2489.pB_res
#print axioms Found.Pnp2489.qB_res
#print axioms Found.Pnp2489.good_of
#print axioms Found.Pnp2489.good_ofL
#print axioms Found.Pnp2489.cnt_gates
#print axioms Found.Pnp2489.cnt_gatesL
#print axioms Found.Pnp2489.ip_xor_rank
#print axioms Found.Pnp2489.dbl_mono
#print axioms Found.Pnp2489.pow2_mono
#print axioms Found.Pnp2489.ip_bottom
