/-
  T330 piece 3149. found/Pnp3149 -- H67 route (i), MagU piece MU3c-28b-6f: the round query list by one program.
  The word program mapR wrapW (Pnp3125) runs over the words of seed m (given by gF, a program on round inputs whose
  value is an encoded word list) in the round query context ctxF (Pnp3147). Its list domain condition RM holds with
  the bound 4|w| (rm_wrapW: each honest string has length at most four times the whole input, len_take, len_drop,
  arW), so the query list qsF is one program (cf_qsF) and its value is the encoded list of window 4's honest
  strings hQs at the round (qsF_val), the shape thrQ_ansH (Pnp3119) takes.
    * len_take, len_drop, arW, rm_wrapW, qIn, qsF, cf_qsF, qsF_val.
  CIC dependence: none.
-/
import found.Pnp3147
import found.Pnp3125
import found.Pnp3131
import lib.Semi
namespace Found.Pnp3149
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp)
open Found.Owf274 (cf_cons2)
open Found.Pnp1001 (mapR RM)
open Found.Pnp3122 (ctx ctxQ Ctx hW hW_val)
open Found.Pnp3125 (CtxOK wrapW ctx_ok cf_mapW mapW_hQs)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn ctxF ctxF_val cf_ctxF)

theorem len_take : forall (k : Nat) (x : List Bool), (List.take k x).length <= x.length
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | k + 1, _ :: x => Nat.succ_le_succ (len_take k x)

theorem len_drop : forall (k : Nat) (x : List Bool), (List.drop k x).length <= x.length
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl 0
  | k + 1, _ :: x => Nat.le_trans (len_drop k x) (Nat.le_succ _)

theorem arW (p1 p2 p3 p4 p5 k t d Y : Nat) (ht : t <= Y) (hd : d <= Y) :
    p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (t + t + 2 + (d + d + 2 + 0)))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (t + t + 2 + (d + d + 2 + 0))))))) + 2 + 0 <= p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0)))))) + 2 + (Y + Y + 2 + 0) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0)))))) + 2 + (Y + Y + 2 + 0)) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0)))))) + 2 + (Y + Y + 2 + 0) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0)))))) + 2 + (Y + Y + 2 + 0))) := by
  have e1 : p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (t + t + 2 + (d + d + 2 + 0)))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (t + t + 2 + (d + d + 2 + 0))))))) + 2 + 0 = (4 * (p1 + p2 + p3 + p4 + p5) + 30) + ((t + t) + (t + t) + ((d + d) + (d + d))) := by lib_nat
  have e2 : p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0)))))) + 2 + (Y + Y + 2 + 0) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0)))))) + 2 + (Y + Y + 2 + 0)) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0)))))) + 2 + (Y + Y + 2 + 0) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0))))) + (p1 + p1 + 2 + (p2 + p2 + 2 + (p3 + p3 + 2 + (p4 + p4 + 2 + (p5 + p5 + 2 + (k + k + 2 + 0)))))) + 2 + (Y + Y + 2 + 0))) = (4 * (p1 + p2 + p3 + p4 + p5) + 30) + ((((Y + Y) + (Y + Y)) + ((Y + Y) + (Y + Y))) + (12 * (p1 + p2 + p3 + p4 + p5) + 16 * k + 82)) := by
    lib_nat
  rw [e1, e2]
  exact Nat.add_le_add_left (Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht ht) (Nat.add_le_add ht ht))
      (Nat.add_le_add (Nat.add_le_add hd hd) (Nat.add_le_add hd hd))) (Nat.le_add_right _ _)) _

/-- **the list domain condition of the word program, with bound 4|w|.** -/
theorem rm_wrapW (a1 a2 a3 a4 a5 : List Bool) (K : Nat) (xs : List (List Bool)) :
    RM Ctx CtxOK wrapW (.add (.add .x .x) (.add .x .x)) (enc (ctx a1 a2 a3 a4 a5 (tr K)) (enc (cList (fun y => y) xs) [])) :=
  ⟨ctx a1 a2 a3 a4 a5 (tr K), xs, rfl, ⟨a1, a2, a3, a4, a5, K, rfl⟩,
    fun x _ => ctx_ok _ x ⟨a1, a2, a3, a4, a5, K, rfl⟩, fun x hx => by
    show (enc (hW (enc (ctx a1 a2 a3 a4 a5 (tr K)) (enc x []))) []).length <= _
    rw [hW_val]
    show _ <= (enc (enc a1 (enc a2 (enc a3 (enc a4 (enc a5 (enc (tr K) [])))))) (enc (cList (fun y => y) xs) [])).length +
      (enc (enc a1 (enc a2 (enc a3 (enc a4 (enc a5 (enc (tr K) [])))))) (enc (cList (fun y => y) xs) [])).length +
      ((enc (enc a1 (enc a2 (enc a3 (enc a4 (enc a5 (enc (tr K) [])))))) (enc (cList (fun y => y) xs) [])).length +
      (enc (enc a1 (enc a2 (enc a3 (enc a4 (enc a5 (enc (tr K) [])))))) (enc (cList (fun y => y) xs) [])).length)
    repeat rw [enc_len]
    exact arW _ _ _ _ _ _ _ _ _ (Nat.le_trans (len_take K x) (Found.Pnp3131.mem_cl hx))
      (Nat.le_trans (len_drop K x) (Found.Pnp3131.mem_cl hx))⟩

section
variable (gF : List Bool -> List Bool) (cg : CompF QIn gF)
  (hg : forall z, QIn z -> Exists fun ws : List (List Bool) => gF z = cList (fun y => y) ws)

/-- the word program input. -/
def qIn (z : List Bool) : List Bool := enc (ctxF z) (enc (gF z) [])

/-- the round query list. -/
def qsF (z : List Bool) : List Bool := enc [] (enc (mapR wrapW [] (qIn gF z)) [])

include cg hg in
/-- **the round query list is one program.** -/
theorem cf_qsF : CompF QIn (qsF gF) := by
  have cI : CompF QIn (qIn gF) :=
    cf_cons2 QIn _ _ cf_ctxF (cf_cons2 QIn _ _ cg (Found.Owf222.cf_nil _))
  have cM : CompF QIn (fun z => mapR wrapW [] (qIn gF z)) :=
    cf_comp QIn _ (qIn gF) (mapR wrapW []) cI (cf_mapW (.add (.add .x .x) (.add .x .x))) (fun z hz => by
      have ⟨ws, e⟩ := hg z hz
      show RM Ctx CtxOK wrapW _ (enc (ctxF z) (enc (gF z) []))
      rw [e]
      exact rm_wrapW _ _ _ _ _ _ ws)
  exact cf_cons2 QIn _ _ (Found.Owf222.cf_nil _) (cf_cons2 QIn _ _ cM (Found.Owf222.cf_nil _))

end

/-- **its value: the encoded list of honest strings of the round** (the shape of thrQ_ansH, Pnp3119). -/
theorem qsF_val (gF : List Bool -> List Bool) (g : Nat -> List (List Bool)) (m n L l : Nat) (c'' y T : List Bool)
    (ps : List (List Bool)) (hL : Found.Pnp3129.LenT T.length (ps ++ [y])) (hI : Found.Pnp3127.InT T (ps ++ [y]))
    (hgv : gF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = cList (fun x => x) (g m)) :
    qsF gF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) =
      enc [] (enc (cList (fun x => x) (Found.Pnp3119.hQs n L l m (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q))
        (ps, y) (g m))) []) := by
  show enc [] (enc (mapR wrapW [] (enc (ctxF _) (enc (gF _) []))) []) = _
  rw [ctxF_val m n L l c'' y T ps hL hI, hgv, mapW_hQs]

end Found.Pnp3149

#print axioms Found.Pnp3149.len_take
#print axioms Found.Pnp3149.len_drop
#print axioms Found.Pnp3149.arW
#print axioms Found.Pnp3149.rm_wrapW
#print axioms Found.Pnp3149.cf_qsF
#print axioms Found.Pnp3149.qsF_val
