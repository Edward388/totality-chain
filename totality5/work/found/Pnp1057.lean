/-
  T330 piece 1057. found/Pnp1057 -- the Karp--Lipton walk from a given prefix is computed (route
  (a)-3: Pnp1049 started the greedy walk at the empty prefix; the swap of Pnp1053 needs it started
  at a prefix v (the outer part of the quantified string), so the start state is now read whole
  from the input enc d (enc (tr R) v)).

  x0P z: the walk state SS (fET z) |fET (sET z)| (sET (sET z)). walkP z: the prefix after
  |fET (sET z)| steps from x0P z. cf_walkP: walkP is computed. walkP_val:
  walkP (enc (encD C o) (enc (tr R) v)) = gr (cOf C o) R v.
    * x0P, walkP, len_arithP, cf_x0P, cf_iterP, cf_walkP, walkP_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1049

namespace Found.Pnp1057

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1013 (fET_le sET_le)
open Found.Pnp1035 (gr)
open Found.Pnp1044 (cOf)
open Found.Pnp679 (Circ)
open Found.Pnp1049 (T SS pS stG iter_stG iter_shape cf_stG cf_pS gr_congr cD_enc)

def x0P (z : List Bool) : List Bool := SS (fET z) (fET (sET z)).length (sET (sET z))

def walkP (z : List Bool) : List Bool := pS (iterL stG (fET (sET z)).length (x0P z))

theorem len_arithP (a n k i l : Nat) (ha : a <= n) (hk : k + i <= n) (hl : l <= n) :
    a + a + 2 + (k + k + 2 + (l + i)) <= 6 * n + 4 := by
  have hk' : k <= n := Nat.le_trans (Nat.le_add_right k i) hk
  have e1 : a + a + 2 + (k + k + 2 + (l + i)) = a + a + k + (k + i) + l + 4 := by lib_nat
  have e2 : n + n + n + n + n + 4 = 5 * n + 4 := by lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha ha) hk') hk) hl) 4) ?_
  rw [e2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_succ 5)) 4

theorem cf_len (f : List Bool -> List Bool) (hf : CompF T f) : CompF T (fun z => tr (f z).length) :=
  cf_comp T T f (fun y => tr y.length) hf (Found.Owf222.cf_len _) (fun _ _ => True.intro)

theorem cf_x0P : CompF T x0P :=
  Found.Owf274.cf_cons2 T _ _ cf_fET
    (Found.Owf274.cf_cons2 T _ _ (cf_len _ (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET))
      (Found.Pnp1013.cf_fs sET sET cf_sET cf_sET))

theorem cf_iterP : CompF T (fun z => iterL stG (fET (sET z)).length (x0P z)) :=
  Found.Owf229.cf_iterG T T stG x0P (fun z => tr (fET (sET z)).length) (fun z => (fET (sET z)).length) cf_stG cf_x0P
    (cf_len _ (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET))
    (fun _ _ => rfl) (.add (.mul (.c 6) .x) (.c 4)) (fun z _ i hi => by
      obtain ⟨k, hk⟩ := Found.Pnp765.le_ex i (fET (sET z)).length (Nat.le_of_lt hi)
      obtain ⟨p', hl, hp⟩ := iter_shape (fET z) i k (sET (sET z))
      refine ⟨True.intro, ?_⟩
      have ex : x0P z = SS (fET z) (i + k) (sET (sET z)) := by
        show SS (fET z) (fET (sET z)).length (sET (sET z)) = _
        rw [hk]
      rw [ex, hp]
      show (enc (fET z) (enc (tr k) p')).length <= 6 * z.length + 4
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, hl]
      refine len_arithP _ _ _ _ _ (fET_le z) ?_ (Nat.le_trans (sET_le _) (sET_le z))
      rw [Nat.add_comm k i, ← hk]
      exact Nat.le_trans (fET_le _) (sET_le z))

theorem cf_walkP : CompF T walkP :=
  cf_comp T T _ pS cf_iterP cf_pS (fun _ _ => True.intro)

theorem walkP_val (C : Circ) (o R : Nat) (v : List Bool) :
    walkP (enc (Found.Pnp760.encD C o) (enc (tr R) v)) = gr (cOf C o) R v := by
  have e1 : sET (enc (Found.Pnp760.encD C o) (enc (tr R) v)) = enc (tr R) v := sET_enc _ _
  have e0 : x0P (enc (Found.Pnp760.encD C o) (enc (tr R) v)) = SS (Found.Pnp760.encD C o) R v := by
    show SS (fET (enc (Found.Pnp760.encD C o) (enc (tr R) v)))
      (fET (sET (enc (Found.Pnp760.encD C o) (enc (tr R) v)))).length
      (sET (sET (enc (Found.Pnp760.encD C o) (enc (tr R) v)))) = _
    rw [fET_enc, e1, fET_enc, sET_enc, Found.Owf147.tr_len]
  show sET (sET (iterL stG (fET (sET (enc (Found.Pnp760.encD C o) (enc (tr R) v)))).length
    (x0P (enc (Found.Pnp760.encD C o) (enc (tr R) v))))) = _
  rw [e0, e1, fET_enc, Found.Owf147.tr_len, iter_stG]
  show sET (sET (enc _ (enc (tr 0) _))) = _
  rw [sET_enc, sET_enc]
  exact gr_congr _ _ (cD_enc C o) R v

end Found.Pnp1057

#print axioms Found.Pnp1057.len_arithP
#print axioms Found.Pnp1057.cf_len
#print axioms Found.Pnp1057.cf_x0P
#print axioms Found.Pnp1057.cf_iterP
#print axioms Found.Pnp1057.cf_walkP
#print axioms Found.Pnp1057.walkP_val
