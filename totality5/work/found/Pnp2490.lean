/-
  T330 piece 2490. found/Pnp2490 -- W37 tool (z), step 9: Sigma_3-SAT against formulas with bottom AND / OR gates of any
  fan-in.
  Walls avoided: W46 (exact), bottom layer of W43, and the parity trap (the target is IP, projected by Pnp2479).
  The class CB of Pnp2489 is closed under projections tau (each input becomes a constant or an input): prjB tau f maps
  a bottom gate to the gate of its surviving literals, or to a constant gate when a literal is fixed against it; the
  rest is unchanged. It computes f at tv x o tau (ev_prjB), has the same gates count and the same bound bndC (len_prj,
  bnd_prj). Composing a CB formula that decides Sig3Lang on length |tI m W| with the template projection of Pnp2479
  gives a CB formula computing IP_m, so under the counting condition of Pnp2489 (sig3_bottom)
    4^(a+1) <= bndC (4^(q+q)) f + 2.
    * half, vr_half, prjLit, prjL, prjG, prjB, prjBL, lv_prj, gv_prj, ev_prjG, ev_prjB, len_prjG, len_prj, bnd_prjG,
      bnd_prj, ip_of_sig3, sig3_bottom.
  CIC dependence: none.
-/
import found.Pnp2489
import found.Pnp2480
import lib.Semi
namespace Found.Pnp2490
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA anyA cntM wrapM)
open Found.Pnp2475 (dbl ipB)
open Found.Pnp2478 (tv)
open Found.Pnp2487 (Lt vr vr_succ lv andL orL)
open Found.Pnp2488 (gateAF gv ev_gateAF)
open Found.Pnp2489 (CB CBL toAB toABL bndC sBC pBC qBC gatesOf gatesL ip_bottom)
open LibAccSig3Bin (Sig3Lang)
open LibAccEwAF2 (asgB)

def half : Nat -> Prod Nat Bool
  | 0 => (0, false)
  | 1 => (0, true)
  | p + 2 => ((half p).1 + 1, (half p).2)

theorem vr_half : forall p : Nat, vr (half p).1 (half p).2 = p
  | 0 => rfl
  | 1 => rfl
  | p + 2 => by
    show vr ((half p).1 + 1) (half p).2 = p + 2
    rw [vr_succ, vr_half p]

/-- A literal under a projection: a constant, or a literal on the new input. -/
def prjLit (τ : Nat -> Sum Bool Nat) (l : Lt) : Sum Bool Lt :=
  match τ (vr l.2.1 l.2.2) with
  | Sum.inl b => Sum.inl (cond l.1 b (!b))
  | Sum.inr p => Sum.inr (l.1, half p)

/-- The surviving literals of a gate of kind k, or none if a literal is fixed against it. -/
def prjL (k : Bool) (τ : Nat -> Sum Bool Nat) : List Lt -> Option (List Lt)
  | [] => some []
  | l :: L => match prjLit τ l, prjL k τ L with
    | Sum.inl c, r => cond (c == k) r none
    | Sum.inr _, none => none
    | Sum.inr l', some L' => some (l' :: L')

def prjG (τ : Nat -> Sum Bool Nat) (k : Bool) (L : List Lt) : CB :=
  match prjL k τ L with
  | none => .gate (!k) []
  | some L' => .gate k L'

mutual
def prjB (τ : Nat -> Sum Bool Nat) : CB -> CB
  | .gate k L => prjG τ k L
  | .neg f => .neg (prjB τ f)
  | .mod3 l => .mod3 (prjBL τ l)
  | .and l => .and (prjBL τ l)
  | .or l => .or (prjBL τ l)
def prjBL (τ : Nat -> Sum Bool Nat) : CBL -> CBL
  | .nil => .nil
  | .cons f l => .cons (prjB τ f) (prjBL τ l)
end

theorem lv_prj (τ : Nat -> Sum Bool Nat) (x : Nat -> Bool) (l : Lt) :
    lv (fun i => tv x (τ i)) l = (match prjLit τ l with | Sum.inl c => c | Sum.inr l' => lv x l') := by
  show cond l.1 (tv x (τ (vr l.2.1 l.2.2))) (!(tv x (τ (vr l.2.1 l.2.2)))) =
    (match (match τ (vr l.2.1 l.2.2) with
      | Sum.inl b => Sum.inl (cond l.1 b (!b)) | Sum.inr p => Sum.inr (l.1, half p)) with
      | Sum.inl c => c | Sum.inr l' => lv x l')
  cases τ (vr l.2.1 l.2.2) with
  | inl b => rfl
  | inr p =>
    show cond l.1 (x p) (!(x p)) = cond l.1 (x (vr (half p).1 (half p).2)) (!(x (vr (half p).1 (half p).2)))
    rw [vr_half]

/-- **A projected gate computes the gate at the projected input.** -/
theorem gv_prj (k : Bool) (τ : Nat -> Sum Bool Nat) (x : Nat -> Bool) : forall L : List Lt,
    gv k L (fun i => tv x (τ i)) = (match prjL k τ L with | none => !k | some L' => gv k L' x)
  | [] => rfl
  | l :: L => by
    have ih := gv_prj k τ x L
    have hl := lv_prj τ x l
    have step : gv k (l :: L) (fun i => tv x (τ i)) =
        cond k (lv (fun i => tv x (τ i)) l && gv k L (fun i => tv x (τ i)))
          (lv (fun i => tv x (τ i)) l || gv k L (fun i => tv x (τ i))) := by
      cases k <;> rfl
    cases hp : prjLit τ l with
    | inl c =>
      have hl' : lv (fun i => tv x (τ i)) l = c := by rw [hl, hp]
      have hm : prjL k τ (l :: L) = cond (c == k) (prjL k τ L) none := by
        show (match prjLit τ l, prjL k τ L with
          | Sum.inl c, r => cond (c == k) r none
          | Sum.inr _, none => none
          | Sum.inr l', some L' => some (l' :: L')) = _
        rw [hp]
      rw [step, hl', ih, hm]
      cases prjL k τ L with
      | none => cases c <;> cases k <;> rfl
      | some L' => cases c <;> cases k <;> rfl
    | inr l' =>
      have hl' : lv (fun i => tv x (τ i)) l = lv x l' := by rw [hl, hp]
      have hm : prjL k τ (l :: L) = (match prjL k τ L with | none => none | some L' => some (l' :: L')) := by
        show (match prjLit τ l, prjL k τ L with
          | Sum.inl c, r => cond (c == k) r none
          | Sum.inr _, none => none
          | Sum.inr l', some L' => some (l' :: L')) = _
        rw [hp]
        cases prjL k τ L <;> rfl
      rw [step, hl', ih, hm]
      cases prjL k τ L with
      | none => generalize lv x l' = t; cases k <;> cases t <;> rfl
      | some L' => cases k <;> rfl

theorem ev_prjG (τ : Nat -> Sum Bool Nat) (x : Nat -> Bool) (k : Bool) (L : List Lt) :
    evA x (toAB (prjG τ k L)) = evA (fun i => tv x (τ i)) (gateAF k L) := by
  rw [ev_gateAF, gv_prj]
  show evA x (toAB (match prjL k τ L with | none => .gate (!k) [] | some L' => .gate k L')) = _
  cases prjL k τ L with
  | none => show evA x (gateAF (!k) []) = !k; cases k <;> rfl
  | some L' => exact ev_gateAF x k L'

mutual
theorem ev_prjB (τ : Nat -> Sum Bool Nat) (x : Nat -> Bool) : forall f : CB,
    evA x (toAB (prjB τ f)) = evA (fun i => tv x (τ i)) (toAB f)
  | .gate k L => ev_prjG τ x k L
  | .neg f => by
    show (!evA x (toAB (prjB τ f))) = !evA (fun i => tv x (τ i)) (toAB f); rw [ev_prjB τ x f]
  | .mod3 l => by
    show (match cntM x 3 (toABL (prjBL τ l)) with | 0 => false | _ + 1 => true) =
      (match cntM (fun i => tv x (τ i)) 3 (toABL l) with | 0 => false | _ + 1 => true)
    rw [(ev_prjBL τ x l).2.2 3]
  | .and l => (ev_prjBL τ x l).1
  | .or l => (ev_prjBL τ x l).2.1
theorem ev_prjBL (τ : Nat -> Sum Bool Nat) (x : Nat -> Bool) : forall l : CBL,
    allA x (toABL (prjBL τ l)) = allA (fun i => tv x (τ i)) (toABL l) /\
    anyA x (toABL (prjBL τ l)) = anyA (fun i => tv x (τ i)) (toABL l) /\
    forall m, cntM x m (toABL (prjBL τ l)) = cntM (fun i => tv x (τ i)) m (toABL l)
  | .nil => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f l => by
    have ih := ev_prjBL τ x l
    have hf := ev_prjB τ x f
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evA x (toAB (prjB τ f)) && allA x (toABL (prjBL τ l))) = (evA _ (toAB f) && allA _ (toABL l))
      rw [hf, ih.1]
    · show (evA x (toAB (prjB τ f)) || anyA x (toABL (prjBL τ l))) = (evA _ (toAB f) || anyA _ (toABL l))
      rw [hf, ih.2.1]
    · show (match evA x (toAB (prjB τ f)) with | true => wrapM m (cntM x m (toABL (prjBL τ l)) + 1) | false => cntM x m (toABL (prjBL τ l))) =
        (match evA (fun i => tv x (τ i)) (toAB f) with | true => wrapM m (cntM (fun i => tv x (τ i)) m (toABL l) + 1) | false => cntM (fun i => tv x (τ i)) m (toABL l))
      rw [hf, ih.2.2 m]
end

theorem len_prjG (τ : Nat -> Sum Bool Nat) (k : Bool) (L : List Lt) : (gatesOf (prjG τ k L)).length = 1 := by
  show (gatesOf (match prjL k τ L with | none => .gate (!k) [] | some L' => .gate k L')).length = 1
  cases prjL k τ L <;> rfl

mutual
theorem len_prj (τ : Nat -> Sum Bool Nat) : forall f : CB, (gatesOf (prjB τ f)).length = (gatesOf f).length
  | .gate k L => len_prjG τ k L
  | .neg f => len_prj τ f
  | .mod3 l => len_prjL τ l
  | .and l => len_prjL τ l
  | .or l => len_prjL τ l
theorem len_prjL (τ : Nat -> Sum Bool Nat) : forall l : CBL, (gatesL (prjBL τ l)).length = (gatesL l).length
  | .nil => rfl
  | .cons f l => by
    show (gatesOf (prjB τ f) ++ gatesL (prjBL τ l)).length = (gatesOf f ++ gatesL l).length
    rw [Found.Pnp2467.len_app, Found.Pnp2467.len_app, len_prj τ f, len_prjL τ l]
end

theorem bnd_prjG (c : Nat) (τ : Nat -> Sum Bool Nat) (k : Bool) (L : List Lt) : bndC c (prjG τ k L) = c := by
  show bndC c (match prjL k τ L with | none => .gate (!k) [] | some L' => .gate k L') = c
  cases prjL k τ L <;> rfl

mutual
theorem bnd_prj (c : Nat) (τ : Nat -> Sum Bool Nat) : forall f : CB, bndC c (prjB τ f) = bndC c f
  | .gate k L => bnd_prjG c τ k L
  | .neg f => by show bndC c (prjB τ f) + 1 = bndC c f + 1; rw [bnd_prj c τ f]
  | .mod3 l => by show sBC c (prjBL τ l) * sBC c (prjBL τ l) = sBC c l * sBC c l; rw [sB_prj c τ l]
  | .and l => pB_prj c τ l
  | .or l => by show qBC c (prjBL τ l) + 1 = qBC c l + 1; rw [qB_prj c τ l]
theorem sB_prj (c : Nat) (τ : Nat -> Sum Bool Nat) : forall l : CBL, sBC c (prjBL τ l) = sBC c l
  | .nil => rfl
  | .cons f l => by show bndC c (prjB τ f) + sBC c (prjBL τ l) = bndC c f + sBC c l; rw [bnd_prj c τ f, sB_prj c τ l]
theorem pB_prj (c : Nat) (τ : Nat -> Sum Bool Nat) : forall l : CBL, pBC c (prjBL τ l) = pBC c l
  | .nil => rfl
  | .cons f l => by show bndC c (prjB τ f) * pBC c (prjBL τ l) = bndC c f * pBC c l; rw [bnd_prj c τ f, pB_prj c τ l]
theorem qB_prj (c : Nat) (τ : Nat -> Sum Bool Nat) : forall l : CBL, qBC c (prjBL τ l) = qBC c l
  | .nil => rfl
  | .cons f l => by
    show (bndC c (prjB τ f) + 1) * qBC c (prjBL τ l) = (bndC c f + 1) * qBC c l; rw [bnd_prj c τ f, qB_prj c τ l]
end

/-- **A CB decider of Sig3Lang gives a CB formula for IP.** -/
theorem ip_of_sig3 (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : m + m + 4 <= 2 ^ W) (f : CB)
    (hf : forall y : List Bool, y.length = (Found.Pnp2479.tI m W).length -> evA (asgB y) (toAB f) = L y) (x : Nat -> Bool) :
    evA x (toAB (prjB (LibAccSatLb.getT (Found.Pnp2479.tI m W)) f)) = ipB m x := by
  rw [ev_prjB]
  have hz : forall j, j < dbl m -> asgB (Found.Pnp2480.lst x (dbl m)) j = x j :=
    fun j hj => Found.Pnp2480.asg_lst (dbl m) x j hj
  have e1 : evA (fun i => tv x (LibAccSatLb.getT (Found.Pnp2479.tI m W) i)) (toAB f) =
      evA (asgB (LibAccBinCnf.fill (asgB (Found.Pnp2480.lst x (dbl m))) (Found.Pnp2479.tI m W))) (toAB f) := by
    apply LibAccCompose.ev_congr
    intro i
    rw [Found.Pnp2480.tv_fill]
    have hs := Found.Pnp2480.sr_get (dbl m) (Found.Pnp2479.tI m W) i (Found.Pnp2480.sr_tI m W)
    revert hs
    cases LibAccSatLb.getT (Found.Pnp2479.tI m W) i with
    | inl b => intro _; rfl
    | inr p => intro hp; exact (hz p hp).symm
  rw [e1, hf (LibAccBinCnf.fill (asgB (Found.Pnp2480.lst x (dbl m))) (Found.Pnp2479.tI m W)) (LibAccNechCount.len_map _ _),
    Found.Pnp2479.fill_tI]
  have h1 : ipB m x = Found.Pnp2479.ipN (asgB (Found.Pnp2480.lst x (dbl m))) 0 m := by
    rw [Found.Pnp2480.ipN_ipB]
    exact Found.Pnp2480.ipB_congr m _ _ (fun j hj => by rw [Nat.zero_add]; exact (hz j hj).symm)
  rw [h1]
  have sp := Found.Pnp2479.sig3_ip (asgB (Found.Pnp2480.lst x (dbl m))) m W hW
  cases e : Found.Pnp2479.ipN (asgB (Found.Pnp2480.lst x (dbl m))) 0 m with
  | true => exact (hL _).2 (sp.2 e)
  | false =>
    cases hl : L (LibAccSig3Bin.encSig3 W (LibAccSig3Bin.shiftF
        (Found.Pnp2464.fC (asgB (Found.Pnp2480.lst x (dbl m))) (Found.Pnp2479.iT m)))) with
    | false => rfl
    | true =>
      have q := sp.1 ((hL _).1 hl)
      rw [e] at q
      exact Bool.noConfusion q

/-- **Sigma_3-SAT against formulas with bottom AND / OR gates of any fan-in.** -/
theorem sig3_bottom (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W q a b : Nat) (hW : m + m + 4 <= 2 ^ W) (hab : a + b = m) (f : CB)
    (hf : forall y : List Bool, y.length = (Found.Pnp2479.tI m W).length -> evA (asgB y) (toAB f) = L y)
    (hc : (gatesOf f).length * 5 ^ m * 2 ^ b + 9 ^ m * 3 ^ q < 5 ^ m * 3 ^ q * 2 ^ b) :
    2 ^ dbl (a + 1) <= bndC (4 ^ (q + q)) f + 2 := by
  have h := ip_bottom m q a b hab (prjB (LibAccSatLb.getT (Found.Pnp2479.tI m W)) f)
    (ip_of_sig3 L hL m W hW f hf) (by rw [len_prj]; exact hc)
  rw [bnd_prj] at h
  exact h

end Found.Pnp2490

#print axioms Found.Pnp2490.vr_half
#print axioms Found.Pnp2490.lv_prj
#print axioms Found.Pnp2490.gv_prj
#print axioms Found.Pnp2490.ev_prjG
#print axioms Found.Pnp2490.ev_prjB
#print axioms Found.Pnp2490.ev_prjBL
#print axioms Found.Pnp2490.len_prjG
#print axioms Found.Pnp2490.len_prj
#print axioms Found.Pnp2490.len_prjL
#print axioms Found.Pnp2490.bnd_prjG
#print axioms Found.Pnp2490.bnd_prj
#print axioms Found.Pnp2490.sB_prj
#print axioms Found.Pnp2490.pB_prj
#print axioms Found.Pnp2490.qB_prj
#print axioms Found.Pnp2490.ip_of_sig3
#print axioms Found.Pnp2490.sig3_bottom
