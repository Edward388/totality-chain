/-
  T330 piece 3380. found/Pnp3380 -- chain 3, step 18t-11h-20o: wire bounds of the relative compiler.
  A relative wire ((i, b), r) of Pnp3332 points to slot i when r is true and to input variable i when r is false. WB n k w
  says that it points inside: i < k for a slot wire and i < n for a variable wire. When all variables of f are below n
  (VarsOK of window 4), the output wire of compRF f points inside its own slots (wire_out), every output wire of a list
  points inside the list's slots (wires_list), and every wire in every slot does too (slots_wires). Shifting by k (shW,
  shS) moves the slot bound by k (WB_sh, allW_sh, allS_sh). This is the second part of the stack invariant for crT.
    * npl, WB, allW, allS, WB_mono, allW_mono, allS_mono, WB_sh, allW_sh, allS_sh, allS_app, allS_pieces, allW_pw,
      wire_out, wires_list, slots_wires, slots_wiresL.
  CIC dependence: none.
-/
import found.Pnp3378
namespace Found.Pnp3380
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp3332 (WR SR shW shS compRF compRL piecesR pwiresR)
open Found.Pnp2467 (len_app)
open LibAccToLC (VarsOK VarsOKL)

/-- a relative wire points inside: below k slots or below n variables. -/
def WB (n k : Nat) (w : WR) : Prop := cond w.2 (w.1.1 < k) (w.1.1 < n)

def allW (n k : Nat) : List WR -> Prop
  | [] => True
  | w :: ws => WB n k w /\ allW n k ws

def allS (n k : Nat) : List SR -> Prop
  | [] => True
  | s :: ss => allW n k s.2.2 /\ allS n k ss

theorem WB_mono (n k k' : Nat) (hk : k <= k') (w : WR) (h : WB n k w) : WB n k' w := by
  cases w with
  | mk a r =>
    cases r with
    | true => exact Nat.lt_of_lt_of_le h hk
    | false => exact h

theorem allW_mono (n k k' : Nat) (hk : k <= k') : forall ws : List WR, allW n k ws -> allW n k' ws
  | [], _ => True.intro
  | w :: ws, h => ⟨WB_mono n k k' hk w h.1, allW_mono n k k' hk ws h.2⟩

theorem allS_mono (n k k' : Nat) (hk : k <= k') : forall ss : List SR, allS n k ss -> allS n k' ss
  | [], _ => True.intro
  | s :: ss, h => ⟨allW_mono n k k' hk s.2.2 h.1, allS_mono n k k' hk ss h.2⟩

theorem WB_sh (n k j : Nat) (w : WR) (h : WB n k w) : WB n (j + k) (shW j w) := by
  cases w with
  | mk a r =>
    cases r with
    | true => exact Nat.add_lt_add_left h j
    | false => exact h

theorem allW_sh (n k j : Nat) : forall ws : List WR, allW n k ws -> allW n (j + k) (ws.map (shW j))
  | [], _ => True.intro
  | w :: ws, h => ⟨WB_sh n k j w h.1, allW_sh n k j ws h.2⟩

theorem allS_sh (n k j : Nat) : forall ss : List SR, allS n k ss -> allS n (j + k) (ss.map (shS j))
  | [], _ => True.intro
  | s :: ss, h => ⟨allW_sh n k j s.2.2 h.1, allS_sh n k j ss h.2⟩

theorem allS_app (n k : Nat) : forall a b : List SR, allS n k a -> allS n k b -> allS n k (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, allS_app n k a b ha.2 hb⟩

theorem allS_pieces (R : Nat) (ps : List Nat) (h n k : Nat) (ws : List WR) (hw : allW n k ws) :
    forall ks : List (Nat × Nat), allS n k (piecesR R ps h ws ks)
  | [] => True.intro
  | _ :: ks => ⟨hw, allS_pieces R ps h n k ws hw ks⟩

theorem allW_pw (n k : Nat) : forall (s c : Nat), s + c <= k -> allW n k (pwiresR s c)
  | _, 0, _ => True.intro
  | s, c + 1, h =>
    ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right s c)) h,
     allW_pw n k (s + 1) c (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s c)) h)⟩

theorem npl : forall ks : List (Nat × Nat), LibAccToLC.nPieces ks = ks.length
  | [] => rfl
  | _ :: ks => congrArg Nat.succ (npl ks)

section
variable (R : Nat) (ps : List Nat) (fac : Nat -> List (Nat × Nat)) (n : Nat)

mutual
/-- **the output wire points inside.** -/
theorem wire_out : forall f : AF, VarsOK n f -> WB n (compRF R ps fac f).1.length (compRF R ps fac f).2
  | .var _, h => h
  | .neg f, h => wire_out f h
  | .andG l, _ => by
    show (compRL R ps fac l).1.length < ((compRL R ps fac l).1 ++ _).length
    rw [len_app]
    exact Nat.lt_succ_self _
  | .orG l, _ => by
    show (compRL R ps fac l).1.length < ((compRL R ps fac l).1 ++ _).length
    rw [len_app]
    exact Nat.lt_succ_self _
  | .modG m l, _ => by
    show (compRL R ps fac l).1.length + LibAccToLC.nPieces (fac m) <
      ((compRL R ps fac l).1 ++ (piecesR R ps (Found.Pnp815.dpL l + 1) (compRL R ps fac l).2 (fac m) ++ _)).length
    rw [len_app, len_app, Found.Pnp3378.len_piecesR, npl]
    exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
/-- **every output wire of a list points inside the list's slots.** -/
theorem wires_list : forall l : AFL, VarsOKL n l -> allW n (compRL R ps fac l).1.length (compRL R ps fac l).2
  | .nil, _ => True.intro
  | .cons f l, h => by
    show allW n ((compRF R ps fac f).1 ++ (compRL R ps fac l).1.map (shS (compRF R ps fac f).1.length)).length
      ((compRF R ps fac f).2 :: (compRL R ps fac l).2.map (shW (compRF R ps fac f).1.length))
    rw [len_app, Found.Pnp3088.map_len]
    exact ⟨WB_mono n _ _ (Nat.le_add_right _ _) _ (wire_out f h.1), allW_sh n _ _ _ (wires_list l h.2)⟩
end

mutual
/-- **every wire in every slot points inside.** -/
theorem slots_wires : forall f : AF, VarsOK n f -> allS n (compRF R ps fac f).1.length (compRF R ps fac f).1
  | .var _, _ => True.intro
  | .neg f, h => slots_wires f h
  | .andG l, h => by
    show allS n ((compRL R ps fac l).1 ++ _).length ((compRL R ps fac l).1 ++ _)
    rw [len_app]
    exact allS_app n _ _ _ (allS_mono n _ _ (Nat.le_succ _) _ (slots_wiresL l h))
      ⟨allW_mono n _ _ (Nat.le_succ _) _ (wires_list R ps fac n l h), True.intro⟩
  | .orG l, h => by
    show allS n ((compRL R ps fac l).1 ++ _).length ((compRL R ps fac l).1 ++ _)
    rw [len_app]
    exact allS_app n _ _ _ (allS_mono n _ _ (Nat.le_succ _) _ (slots_wiresL l h))
      ⟨allW_mono n _ _ (Nat.le_succ _) _ (wires_list R ps fac n l h), True.intro⟩
  | .modG m l, h => by
    show allS n ((compRL R ps fac l).1 ++ (piecesR R ps (Found.Pnp815.dpL l + 1) (compRL R ps fac l).2 (fac m) ++
      [(LibAccToLC.tMain R (Found.Pnp815.dpL l + 1), (LibAccLayerC.GK.orK,
        pwiresR (compRL R ps fac l).1.length (LibAccToLC.nPieces (fac m))))])).length _
    rw [len_app, len_app, Found.Pnp3378.len_piecesR, npl]
    have hk : (compRL R ps fac l).1.length <= (compRL R ps fac l).1.length + ((fac m).length + 1) := Nat.le_add_right _ _
    refine allS_app n _ _ _ (allS_mono n _ _ hk _ (slots_wiresL l h))
      (allS_app n _ _ _ (allS_pieces R ps _ n _ _ (allW_mono n _ _ hk _ (wires_list R ps fac n l h)) _) ⟨?_, True.intro⟩)
    show allW n _ (pwiresR (compRL R ps fac l).1.length (LibAccToLC.nPieces (fac m)))
    rw [npl]
    exact allW_pw n _ _ _ (Nat.add_le_add_left (Nat.le_succ _) _)
theorem slots_wiresL : forall l : AFL, VarsOKL n l -> allS n (compRL R ps fac l).1.length (compRL R ps fac l).1
  | .nil, _ => True.intro
  | .cons f l, h => by
    show allS n ((compRF R ps fac f).1 ++ (compRL R ps fac l).1.map (shS (compRF R ps fac f).1.length)).length
      ((compRF R ps fac f).1 ++ (compRL R ps fac l).1.map (shS (compRF R ps fac f).1.length))
    rw [len_app, Found.Pnp3088.map_len]
    exact allS_app n _ _ _ (allS_mono n _ _ (Nat.le_add_right _ _) _ (slots_wires f h.1)) (allS_sh n _ _ _ (slots_wiresL l h.2))
end
end

end Found.Pnp3380

#print axioms Found.Pnp3380.WB_mono
#print axioms Found.Pnp3380.allW_mono
#print axioms Found.Pnp3380.allS_mono
#print axioms Found.Pnp3380.WB_sh
#print axioms Found.Pnp3380.allW_sh
#print axioms Found.Pnp3380.allS_sh
#print axioms Found.Pnp3380.allS_app
#print axioms Found.Pnp3380.allS_pieces
#print axioms Found.Pnp3380.allW_pw
#print axioms Found.Pnp3380.npl
#print axioms Found.Pnp3380.wire_out
#print axioms Found.Pnp3380.wires_list
#print axioms Found.Pnp3380.slots_wires
#print axioms Found.Pnp3380.slots_wiresL
