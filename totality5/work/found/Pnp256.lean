/-
  T330 piece 256. found/Pnp256 -- the shape of a lenient step (route W, W3 step U4 (c)).

  On every state enc (1^pc) (enc c (encR rs)) with |c| < |rs|, the lenient step returns
  enc (1^pc') (encR rs') with pc' <= pc + 1 or pc' <= |c|, the same number of registers, and a
  coded register list at most 2 longer. This bounds the lengths along any lenient run.
    * Shape, shape_sel, tk1_len;
    * shape_push, shape_pop, shape_jmp, shape_halt, shape_step.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp255
import found.Pnp250

namespace Found.Pnp256

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Pnp238 (readUn)
open Found.Pnp239 (nthR updL)
open Found.Pnp241 (selE wF bitA bitB)
open Found.Pnp243 (encR readF read_val)
open Found.Pnp244 (writeF write_val)
open Found.Pnp245 (len_updL)
open Found.Pnp246 (dp_len lead_le ru2_len)
open Found.Pnp250 (upd_len)
open Found.Pnp254 (sel0 len_wF)
open Found.Pnp255 (sl_vals codeL codeL_len curK w1K w2K w3K pushK popK jmpK haltK stepK stepL)

def Shape (pc : Nat) (c : List Bool) (rs : List (List Bool)) (y : List Bool) : Prop :=
  Exists fun pc' : Nat => Exists fun rs' : List (List Bool) =>
    y = enc (tr pc') (encR rs') /\ (pc' <= pc + 1 \/ pc' <= c.length) /\ rs'.length = rs.length /\
    (encR rs').length <= (encR rs).length + 2

theorem shape_sel (pc : Nat) (c : List Bool) (rs : List (List Bool)) (X Y : List Bool) (x : Nat)
    (hX : Shape pc c rs X) (hY : Shape pc c rs Y) : Shape pc c rs (selE X Y x 0) := by
  cases sel0 X Y x with
  | inl h => rw [h]; exact hX
  | inr h => rw [h]; exact hY

theorem tk1_len : forall l : List Bool, (tk 1 l).length <= 1
  | [] => Nat.zero_le 1
  | b :: l => by
    show (b :: tk 0 l).length <= 1
    rw [Found.Pnp241.tk0]
    exact Nat.le_refl 1

theorem pushA (L L' o v : Nat) (e : L' + (o + o) = L + (v + v)) (hv : v <= o + 1) : L' <= L + 2 := by
  have g : L + ((o + 1) + (o + 1)) = (L + 2) + (o + o) := by lib_nat
  exact Found.Owf117.cancel_r _ _ _ (Nat.le_trans (Nat.le_of_eq e)
    (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hv hv) L) (Nat.le_of_eq g)))

theorem popA (L L' o v : Nat) (e : L' + (o + o) = L + (v + v)) (hv : v <= o) : L' <= L + 2 :=
  Nat.le_trans (Found.Owf117.cancel_r _ _ _ (Nat.le_trans (Nat.le_of_eq e)
    (Nat.add_le_add_left (Nat.add_le_add hv hv) L))) (Nat.le_add_right _ _)

section
variable (pc : Nat) (c : List Bool) (rs : List (List Bool)) (hl : c.length < rs.length)

def zS : List Bool := enc (tr pc) (enc c (encR rs))

theorem zpc : Found.Pnp246.pcE (zS pc c rs) = tr pc := (sl_vals pc c rs).1

theorem zr : Found.Pnp246.rE (zS pc c rs) = encR rs := (sl_vals pc c rs).2.2

theorem k_len : (codeL (zS pc c rs)).length <= c.length := codeL_len pc c rs

include hl in
theorem r_lt : lead (wF (codeL (zS pc c rs))) < rs.length :=
  Nat.lt_of_le_of_lt (Nat.le_trans (lead_le _) (Nat.le_trans (len_wF _) (k_len pc c rs))) hl

include hl in
theorem cur_val : curK (zS pc c rs) (codeL (zS pc c rs)) = nthR rs (lead (wF (codeL (zS pc c rs)))) := by
  show readF (enc (tr (lead (wF (codeL (zS pc c rs))))) (Found.Pnp246.rE (zS pc c rs))) = _
  rw [zr pc c rs]
  exact read_val _ rs (r_lt pc c rs hl)

include hl in
theorem shape_push : Shape pc c rs (pushK (zS pc c rs) (codeL (zS pc c rs))) := by
  have hr := r_lt pc c rs hl
  let r := lead (wF (codeL (zS pc c rs)))
  let v := tk 1 (readUn (wF (codeL (zS pc c rs)))).2 ++ curK (zS pc c rs) (codeL (zS pc c rs))
  refine Exists.intro (pc + 1) (Exists.intro (updL rs r v) (And.intro ?_ (And.intro (Or.inl (Nat.le_refl _))
    (And.intro (len_updL rs r v hr) ?_))))
  · show enc (true :: Found.Pnp246.pcE (zS pc c rs)) (writeF (enc (tr r) (enc v (Found.Pnp246.rE (zS pc c rs))))) = _
    rw [zpc pc c rs, zr pc c rs, write_val r v rs hr]
    rfl
  · have e := upd_len v rs r hr
    have hv : v.length <= (nthR rs r).length + 1 := by
      show (tk 1 (readUn (wF (codeL (zS pc c rs)))).2 ++ curK (zS pc c rs) (codeL (zS pc c rs))).length <= _
      rw [Found.Pnp238.len_app', cur_val pc c rs hl, Nat.add_comm]
      exact Nat.add_le_add_left (tk1_len _) _
    exact pushA _ _ _ _ e hv

theorem w_le (k : List Bool) : (wF k).length <= k.length := len_wF k

theorem shape_pc (k : List Bool) (hk : k.length <= c.length) (y : Nat) (x : Nat) :
    Exists fun p : Nat => selE (tr (lead (w1K k))) (selE (tr (lead (w2K k))) (tr (lead (w3K k))) y 0) x 0 = tr p /\
      p <= c.length := by
  have h1 : lead (w1K k) <= c.length :=
    Nat.le_trans (lead_le _) (Nat.le_trans (ru2_len _) (Nat.le_trans (len_wF k) hk))
  have h2 : lead (w2K k) <= c.length :=
    Nat.le_trans (lead_le _) (Nat.le_trans (ru2_len _) (Nat.le_trans (ru2_len _) (Nat.le_trans (len_wF k) hk)))
  have h3 : lead (w3K k) <= c.length :=
    Nat.le_trans (lead_le _) (Nat.le_trans (ru2_len _) (Nat.le_trans (ru2_len _)
      (Nat.le_trans (ru2_len _) (Nat.le_trans (len_wF k) hk))))
  cases sel0 (tr (lead (w1K k))) (selE (tr (lead (w2K k))) (tr (lead (w3K k))) y 0) x with
  | inl h => rw [h]; exact Exists.intro _ (And.intro rfl h1)
  | inr h =>
    rw [h]
    cases sel0 (tr (lead (w2K k))) (tr (lead (w3K k))) y with
    | inl h' => rw [h']; exact Exists.intro _ (And.intro rfl h2)
    | inr h' => rw [h']; exact Exists.intro _ (And.intro rfl h3)

include hl in
theorem shape_pop : Shape pc c rs (popK (zS pc c rs) (codeL (zS pc c rs))) := by
  have hr := r_lt pc c rs hl
  let k := codeL (zS pc c rs)
  let r := lead (wF k)
  let cur := curK (zS pc c rs) k
  have ⟨p, hp, hpc⟩ := shape_pc c k (k_len pc c rs) (lead (tk 1 cur)) (tk 1 cur).length
  refine Exists.intro p (Exists.intro (updL rs r (dp 1 cur)) (And.intro ?_ (And.intro (Or.inr hpc)
    (And.intro (len_updL rs r _ hr) ?_))))
  · show enc (selE (tr (lead (w1K k))) (selE (tr (lead (w2K k))) (tr (lead (w3K k))) (lead (tk 1 cur)) 0)
      (tk 1 cur).length 0) (writeF (enc (tr r) (enc (dp 1 cur) (Found.Pnp246.rE (zS pc c rs))))) = _
    rw [hp, zr pc c rs, write_val r _ rs hr]
  · have e := upd_len (dp 1 cur) rs r hr
    have hv : (dp 1 cur).length <= (nthR rs r).length := by
      rw [<- cur_val pc c rs hl]; exact dp_len 1 _
    exact popA _ _ _ _ e hv

theorem shape_jmp : Shape pc c rs (jmpK (zS pc c rs) (codeL (zS pc c rs))) := by
  refine Exists.intro (lead (wF (codeL (zS pc c rs)))) (Exists.intro rs (And.intro ?_ (And.intro
    (Or.inr (Nat.le_trans (lead_le _) (Nat.le_trans (len_wF _) (k_len pc c rs)))) (And.intro rfl (Nat.le_add_right _ _)))))
  show enc (tr _) (Found.Pnp246.rE (zS pc c rs)) = _
  rw [zr pc c rs]

theorem shape_halt : Shape pc c rs (haltK (zS pc c rs)) := by
  refine Exists.intro pc (Exists.intro rs (And.intro ?_ (And.intro (Or.inl (Nat.le_succ _))
    (And.intro rfl (Nat.le_add_right _ _)))))
  show enc (Found.Pnp246.pcE (zS pc c rs)) (Found.Pnp246.rE (zS pc c rs)) = _
  rw [zpc pc c rs, zr pc c rs]

include hl in
theorem shape_step : Shape pc c rs (stepL (zS pc c rs)) :=
  shape_sel pc c rs _ _ _
    (shape_sel pc c rs _ _ _ (shape_push pc c rs hl) (shape_pop pc c rs hl))
    (shape_sel pc c rs _ _ _ (shape_jmp pc c rs) (shape_halt pc c rs))

end

end Found.Pnp256

#print axioms Found.Pnp256.shape_sel
#print axioms Found.Pnp256.tk1_len
#print axioms Found.Pnp256.pushA
#print axioms Found.Pnp256.popA
#print axioms Found.Pnp256.cur_val
#print axioms Found.Pnp256.shape_push
#print axioms Found.Pnp256.shape_pc
#print axioms Found.Pnp256.shape_pop
#print axioms Found.Pnp256.shape_jmp
#print axioms Found.Pnp256.shape_halt
#print axioms Found.Pnp256.shape_step
#print axioms Found.Pnp256.zpc
#print axioms Found.Pnp256.zr
#print axioms Found.Pnp256.k_len
#print axioms Found.Pnp256.r_lt
#print axioms Found.Pnp256.w_le
