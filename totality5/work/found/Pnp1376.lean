/-
  T330 piece 1376. found/Pnp1376 -- the source cells of a readout are the window cells rdC (route
  (a)-2, step (viii), PNP_MAP note 91 progress 67): hsrc_of gives the hypothesis hsrc of out_F2. The
  readout reads F1 cells from the segment start st = segI lo sz of the register; these cells lie in
  the segment of lo (hseg), so rdC reads them from the last toucher of that segment (or from the
  start configuration when there is none, with an empty start register). When the claimed source
  list decodes to srcL padded with none cells (hl_entry, Pnp1369) and the readout skip field F0 plus
  the segment start of the source is st, the cell rdC at st + e is the cell F0 + e of the claimed
  list. nthC_pad: padding with none cells does not change any cell; nth_beyond: no cell past the end).

  nth_beyond, nthC_pad, hsrc_of.
    * nthC_pad, hsrc_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1375
import found.Pnp1347

namespace Found.Pnp1376

open Found.Pnp20 (Cfg)
open Found.Pnp731 (nthC)
open Found.Pnp1346 (nN appO)
open Found.Pnp1347 (nth_appL nth_appR nth_nN)
open Found.Pnp743 (Val v0 rdC nthLL)
open Found.Pnp741 (nthA)
open Found.Pnp740 (nthP touchH)
open Found.Pnp707 (segI)
open Found.Pnp692 (lastB)
open Found.Pnp1320 (srcV srcL srcK)

theorem nth_beyond : forall (l : List (Option Bool)) (d : Nat), nthC l (l.length + d) = none
  | [], _ => rfl
  | _ :: l, d => by
    have e : l.length + 1 + d = (l.length + d) + 1 := Nat.add_right_comm _ _ _
    show nthC (_ :: l) (l.length + 1 + d) = none
    rw [e]; exact nth_beyond l d

theorem nthC_pad : forall (l : List (Option Bool)) (j i : Nat), nthC (appO l (nN j)) i = nthC l i
  | [], j, i => nth_nN j i
  | _ :: _, _, 0 => rfl
  | _ :: l, j, i + 1 => nthC_pad l j i

/-- The source cells of a readout are the window cells. -/
theorem hsrc_of (c : Cfg) (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (wn r : Nat)
    (hc : c.regs r = []) (Lc : List (Option Bool)) (j F0 F1 : Nat)
    (hl : Lc = appO (srcL sz H vals wn r 0) (nN j))
    (hseg : forall e, e < F1 -> segI sz (segI sz (nthP (H wn) r).1 * sz + e) = segI sz (nthP (H wn) r).1)
    (hk : F0 + srcK sz H wn r 0 = segI sz (nthP (H wn) r).1 * sz) :
    forall e, e < F1 -> rdC c sz H vals wn r (segI sz (nthP (H wn) r).1 * sz + e) = nthC Lc (F0 + e) := by
  intro e he
  have hb : Nat.beq (segI sz (segI sz (nthP (H wn) r).1 * sz + e)) (segI sz (nthP (H wn) r).1) = true := by
    rw [hseg e he]; exact Found.Pnp1279.beq_self _
  show (match lastB (touchH sz H r (segI sz (nthP (H wn) r).1 +
      (match Nat.beq (segI sz (segI sz (nthP (H wn) r).1 * sz + e)) (segI sz (nthP (H wn) r).1) with
        | true => 0 | false => 1))) wn with
    | none => Found.Pnp672.cellB (c.regs r) (segI sz (nthP (H wn) r).1 * sz + e)
    | some w' => nthC (nthLL (nthA v0 vals (r + r +
        (match Nat.beq (segI sz (segI sz (nthP (H wn) r).1 * sz + e)) (segI sz (nthP (H wn) r).1) with
          | true => 0 | false => 1) + 1)).2 r)
        (segI sz (nthP (H wn) r).1 * sz + e - segI sz (nthP (H w') r).1 * sz)) = _
  rw [hb, hl, nthC_pad]
  have hs : srcV sz H wn r 0 = lastB (touchH sz H r (segI sz (nthP (H wn) r).1 + 0)) wn := rfl
  cases h : lastB (touchH sz H r (segI sz (nthP (H wn) r).1 + 0)) wn with
  | none =>
    have e1 : srcL sz H vals wn r 0 = [] := by
      show (match srcV sz H wn r 0 with | none => [] | some _ => _) = []; rw [hs, h]
    rw [e1, hc]; rfl
  | some w' =>
    have e1 : srcL sz H vals wn r 0 = nthLL (nthA v0 vals (r + r + 0 + 1)).2 r := by
      show (match srcV sz H wn r 0 with | none => [] | some _ => _) = _; rw [hs, h]
    have e2 : srcK sz H wn r 0 = segI sz (nthP (H w') r).1 * sz := by
      show (match srcV sz H wn r 0 with | none => 0 | some w'' => segI sz (nthP (H w'') r).1 * sz) = _; rw [hs, h]
    rw [e1, <- hk, e2]
    have e3 : F0 + segI sz (nthP (H w') r).1 * sz + e - segI sz (nthP (H w') r).1 * sz = F0 + e := by
      have g : F0 + segI sz (nthP (H w') r).1 * sz + e = segI sz (nthP (H w') r).1 * sz + (F0 + e) := by lib_nat
      rw [g]; exact Found.Pnp1316.add_sub_l _ _
    show nthC (nthLL (nthA v0 vals (r + r + 0 + 1)).2 r)
      (F0 + segI sz (nthP (H w') r).1 * sz + e - segI sz (nthP (H w') r).1 * sz) = _
    rw [e3]

end Found.Pnp1376

#print axioms Found.Pnp1376.nth_beyond
#print axioms Found.Pnp1376.nthC_pad
#print axioms Found.Pnp1376.hsrc_of
