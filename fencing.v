(******************************************************************************)
(*                                                                            *)
(*        Fencing Priority: Right-of-Way for Foil/Sabre Exchanges             *)
(*                                                                            *)
(*   Models attack/parry/riposte/point-in-line states, light outcomes,        *)
(*   and arbiter calls. Intended to prove:                                    *)
(*   - Point-in-line must be displaced before attack scores.                  *)
(*   - Parry-riposte defeats ongoing attack.                                  *)
(*   - Simultaneous attacks yield no priority.                                *)
(*                                                                            *)
(*   "The fencing strip is the mirror of the soul." -- Aldo Nadi              *)
(*                                                                            *)
(*   Author: Charles C. Norton                                                 *)
(*   Date: December 2025                                                      *)
(*                                                                            *)
(******************************************************************************)

From Coq Require Import Bool.Bool Lia Arith.PeanoNat Lists.List.
Import ListNotations.

Set Implicit Arguments.

Module FencingPriority.

  (** Blade state for a single fencer. *)
  Inductive BladeState :=
  | Neutral
  | PointInLine
  | Attack
  | Parry
  | Riposte
  | Remise.

  (** Scoring machine lights. *)
  Inductive Light := LLeft | LRight | LBoth | Dark.

  (** Arbiter calls. *)
  Inductive Call := PointLeft | PointRight | Simultaneous | NoPoint.

  (** Minimal per-fencer snapshot. *)
  Record Fencer := {
    st : BladeState;
    line_displaced : bool;  (* true if opponent has displaced the line *)
    has_parried : bool      (* remembers if a parry was taken for riposte legality *)
  }.

  (** Priority weight; higher is stronger right-of-way. *)
  Definition priority (f:Fencer) : nat :=
    match st f with
    | PointInLine => if line_displaced f then 0 else 3
    | Riposte => 2
    | Attack => 1
    | Remise => 1
    | Parry => 0
    | Neutral => 0
    end.

  Definition valid_line (f:Fencer) : Prop :=
    st f = PointInLine /\ line_displaced f = false.

  Definition offensive (f:Fencer) : Prop :=
    st f = Attack \/ st f = Remise.

  Definition riposte_ready (f:Fencer) : Prop :=
    st f = Riposte /\ has_parried f = true.

  Lemma priority_of_valid_line : forall f,
    valid_line f -> priority f = 3.
  Proof.
    intros f. destruct f as [s l p]. simpl. intros [Hs Hld].
    simpl in Hs, Hld. rewrite Hs, Hld. reflexivity.
  Qed.

  Lemma priority_attack : forall f,
    st f = Attack -> priority f = 1.
  Proof. intros f H; destruct f; simpl in *; subst; reflexivity. Qed.

  Lemma priority_riposte : forall f,
    st f = Riposte -> priority f = 2.
  Proof. intros f H; destruct f; simpl in *; subst; reflexivity. Qed.

  (** Actions applied to a fencer within an exchange timeline. *)
  Inductive Action :=
  | EstablishLine
  | DisplaceLine
  | StartAttack
  | TakeParry
  | LaunchRiposte
  | LaunchRemise
  | Recover
  | NoOp.

  (** State transition for one fencer. *)
  Definition advance (a:Action) (f:Fencer) : Fencer :=
    match a with
    | EstablishLine => {| st := PointInLine; line_displaced := false; has_parried := false |}
    | DisplaceLine => {| st := st f; line_displaced := true; has_parried := has_parried f |}
    | StartAttack => {| st := Attack; line_displaced := line_displaced f; has_parried := false |}
    | TakeParry => {| st := Parry; line_displaced := line_displaced f; has_parried := true |}
    | LaunchRiposte =>
        if has_parried f
        then {| st := Riposte; line_displaced := line_displaced f; has_parried := true |}
        else {| st := Neutral; line_displaced := line_displaced f; has_parried := false |}
    | LaunchRemise => {| st := Remise; line_displaced := line_displaced f; has_parried := has_parried f |}
    | Recover => {| st := Neutral; line_displaced := false; has_parried := false |}
    | NoOp => f
    end.

  (** A riposte is only produced when a parry flag is set. *)
  Lemma advance_riposte_requires_parry :
    forall f,
      st (advance LaunchRiposte f) = Riposte ->
      has_parried f = true.
  Proof.
    intros f. unfold advance. destruct (has_parried f); simpl; congruence.
  Qed.

  (** Taking parry sets the flag; other actions preserve or clear as defined. *)
  Lemma advance_parry_sets_flag :
    forall f, has_parried (advance TakeParry f) = true.
  Proof. intros f; reflexivity. Qed.

  Lemma displacing_line_zeroes_priority :
    forall f, priority (advance DisplaceLine f) <= priority f.
  Proof.
    intros [st ld hp]; simpl; destruct st; simpl; try reflexivity;
      destruct ld; simpl; [apply le_n|apply Nat.le_0_l].
  Qed.

  (** Decide call from lights and right-of-way. *)
  Definition arbiter (l:Fencer) (r:Fencer) (lg:Light) : Call :=
    let pl := priority l in
    let pr := priority r in
    match lg with
    | Dark => NoPoint
    | LLeft =>
        if pr <? pl then PointLeft else NoPoint
    | LRight =>
        if pl <? pr then PointRight else NoPoint
  | LBoth =>
      if pr <? pl then PointLeft
      else if pl <? pr then PointRight
      else Simultaneous
  end.

  (** Timing-aware contacts and machine lamps. *)
  Record Contacts := { cL : option nat; cR : option nat }.

  Parameter lockout_ticks : nat.

  Definition lights_of_contacts (ct:Contacts) : Light :=
    match ct.(cL), ct.(cR) with
    | None, None => Dark
    | Some _, None => LLeft
    | None, Some _ => LRight
    | Some tL, Some tR =>
        let dt := (if tL <=? tR then tR - tL else tL - tR) in
        if Nat.leb dt lockout_ticks then LBoth
        else if tL <? tR then LLeft else LRight
    end.

  (** Paired view of an exchange. *)
  Record Bout := { left : Fencer; right : Fencer }.

  Record ExchangeEvent := { aL : Action; aR : Action; contact : Contacts }.

  Definition step_bout (b:Bout) (e:ExchangeEvent) : Bout * Call :=
    let l' := advance (aL e) (left b) in
    let r' := advance (aR e) (right b) in
    let lg := lights_of_contacts (contact e) in
    ({| left := l'; right := r' |}, arbiter l' r' lg).

  Fixpoint run (b:Bout) (evs:list ExchangeEvent) : Bout * list Call :=
    match evs with
    | nil => (b, nil)
    | e :: rest =>
        let bc := step_bout b e in
        let rc := run (fst bc) rest in
        (fst rc, (snd bc) :: (snd rc))
    end.

  Lemma run_call_length :
    forall b evs,
      length (snd (run b evs)) = length evs.
  Proof.
    intros b evs; revert b.
    induction evs as [|e rest IH]; intros b; simpl.
    - reflexivity.
    - specialize (IH (fst (step_bout b e))).
      simpl in IH. apply f_equal. exact IH.
  Qed.

  Definition sets_parry (a:Action) : bool :=
    match a with TakeParry => true | _ => false end.

  Lemma advance_preserves_parry_false :
    forall a f,
      has_parried f = false ->
      sets_parry a = false ->
      has_parried (advance a f) = false.
  Proof.
    intros a f Hp Hset. destruct a; simpl in *; try discriminate; try reflexivity;
      try (rewrite Hp; reflexivity).
  Qed.

  Definition no_left_parry (evs:list ExchangeEvent) : Prop :=
    forall e, In e evs -> sets_parry (aL e) = false.

  Lemma run_preserves_parry_flag_left_false :
    forall b evs,
      has_parried (left b) = false ->
      no_left_parry evs ->
      has_parried (left (fst (run b evs))) = false.
  Proof.
    intros b evs; revert b.
    induction evs as [|e rest IH]; intros b Hflag Hnop; simpl.
    - exact Hflag.
    - pose proof (Hnop e (or_introl eq_refl)) as Hhead.
      assert (Htail : no_left_parry rest).
      { intros e' Hin. apply Hnop. simpl. right; exact Hin. }
      set (bc := step_bout b e).
      assert (Hflag_bc : has_parried (left (fst bc)) = false).
      { unfold bc, step_bout. destruct b as [bl br]; simpl in *.
        eapply advance_preserves_parry_false; eauto. }
      apply IH; assumption.
  Qed.

  Definition neutral_fencer : Fencer :=
    {| st := Neutral; line_displaced := false; has_parried := false |}.

  (** Establishing line vs immediate attack; double-light awards the intact line. *)
  Lemma establish_line_vs_attack_double :
    let b := {| left := neutral_fencer; right := neutral_fencer |} in
    snd (step_bout b {| aL := EstablishLine; aR := StartAttack; contact := {| cL := Some 0; cR := Some 0 |} |}) = PointLeft.
  Proof. reflexivity. Qed.

  (** Parry then riposte defeats a continuing attack on a double-light. *)
  Lemma parry_riposte_beats_attack_double :
    forall ld rd,
      snd (step_bout {| left := {| st := Parry; line_displaced := ld; has_parried := true |};
                        right := {| st := Attack; line_displaced := rd; has_parried := false |} |}
                     {| aL := LaunchRiposte; aR := NoOp; contact := {| cL := Some 0; cR := Some 0 |} |})
      = PointLeft.
  Proof. intros; reflexivity. Qed.

  (** Simultaneous fresh attacks produce no single priority. *)
  Lemma simultaneous_attacks_double :
    let b := {| left := neutral_fencer; right := neutral_fencer |} in
    snd (step_bout b {| aL := StartAttack; aR := StartAttack; contact := {| cL := Some 0; cR := Some 0 |} |}) = Simultaneous.
  Proof. reflexivity. Qed.

  (** Point-in-line must be displaced; otherwise it holds right-of-way over attack. *)
  Lemma line_beats_attack_both :
    forall l r,
      st l = PointInLine ->
      line_displaced l = false ->
      st r = Attack ->
      arbiter l r LBoth = PointLeft.
  Proof.
    intros l r Hls Hdisp Hrs.
    destruct l; destruct r; simpl in *.
    subst. simpl. reflexivity.
  Qed.

  (** A riposte has priority over the original attack on a double-light. *)
  Lemma riposte_beats_attack_both :
    forall l r,
      st l = Riposte ->
      st r = Attack ->
      arbiter l r LBoth = PointLeft.
  Proof.
    intros l r Hls Hrs. unfold arbiter, priority. rewrite Hls, Hrs. simpl. reflexivity.
  Qed.

  (** Simultaneous attacks give no exclusive priority. *)
  Lemma simultaneous_attacks :
    forall l r,
      st l = Attack ->
      st r = Attack ->
      arbiter l r LBoth = Simultaneous.
  Proof.
    intros l r Hls Hrs. unfold arbiter, priority. rewrite Hls, Hrs. simpl. reflexivity.
  Qed.

  (****************************************************************)
  (** Timed extension with freshness windows for threats/parries. *)
  (****************************************************************)

  Section Timed.

    (** Track timestamps for threats (attacks/ripostes) and parries. *)
    Record TFencer := {
      base : Fencer;
      last_threat : option nat;  (* tick when an attacking threat was (re)established *)
      last_parry : option nat    (* tick of most recent parry *)
    }.

    (** Time windows for priority freshness. *)
    Parameter threat_fresh_ticks : nat.
    Parameter riposte_fresh_ticks : nat.

    (** Freshness predicate: event time within [window] of [now]. *)
    Definition fresh_since (now:nat) (t0:option nat) (window:nat) : bool :=
      match t0 with
      | None => false
      | Some t => (t <=? now) && ((now - t) <=? window)
      end.

    (** Time-aware priority: stale threats lose right-of-way. *)
    Definition priority_at (now:nat) (f:TFencer) : nat :=
      match st (base f) with
      | PointInLine => if line_displaced (base f) then 0 else 3
      | Riposte =>
          if fresh_since now (last_threat f) riposte_fresh_ticks
          then 2 else 0
      | Attack | Remise =>
          if fresh_since now (last_threat f) threat_fresh_ticks
          then 1 else 0
      | Parry => 0
      | Neutral => 0
      end.

    (** Timed actions update timestamps alongside blade state. *)
    Definition advance_t (now:nat) (a:Action) (f:TFencer) : TFencer :=
      match a with
      | EstablishLine =>
          {| base := advance EstablishLine (base f);
             last_threat := None; last_parry := None |}
      | DisplaceLine =>
          {| base := advance DisplaceLine (base f);
             last_threat := last_threat f; last_parry := last_parry f |}
      | StartAttack =>
          {| base := advance StartAttack (base f);
             last_threat := Some now; last_parry := last_parry f |}
      | TakeParry =>
          {| base := advance TakeParry (base f);
             last_threat := None; last_parry := Some now |}
      | LaunchRiposte =>
          let b' := advance LaunchRiposte (base f) in
          {| base := b';
             last_threat :=
               if has_parried (base f) then Some now else None;
             last_parry := last_parry f |}
      | LaunchRemise =>
          {| base := advance LaunchRemise (base f);
             last_threat := Some now; last_parry := last_parry f |}
      | Recover =>
          {| base := advance Recover (base f);
             last_threat := None; last_parry := None |}
      | NoOp => f
      end.

    (** Timed arbiter uses time-aware priority. *)
    Definition arbiter_t (now:nat) (l r:TFencer) (lg:Light) : Call :=
      let pl := priority_at now l in
      let pr := priority_at now r in
      match lg with
      | Dark => NoPoint
      | LLeft =>
          if pr <? pl then PointLeft else NoPoint
      | LRight =>
          if pl <? pr then PointRight else NoPoint
      | LBoth =>
          if pr <? pl then PointLeft
          else if pl <? pr then PointRight
          else Simultaneous
      end.

    (** Timed exchange events carry the absolute tick. *)
    Record TExchangeEvent := { tick : nat; eL : Action; eR : Action; eContact : Contacts }.

    Record TBout := { tleft : TFencer; tright : TFencer }.

    Definition step_tbout (b:TBout) (e:TExchangeEvent) : TBout * Call :=
      let l' := advance_t (tick e) (eL e) (tleft b) in
      let r' := advance_t (tick e) (eR e) (tright b) in
      let lg := lights_of_contacts (eContact e) in
      ({| tleft := l'; tright := r' |}, arbiter_t (tick e) l' r' lg).

    Fixpoint run_t (b:TBout) (evs:list TExchangeEvent) : TBout * list Call :=
      match evs with
      | nil => (b, nil)
      | e :: rest =>
          let bc := step_tbout b e in
          let rc := run_t (fst bc) rest in
          (fst rc, (snd bc) :: (snd rc))
      end.

    Lemma run_t_call_length :
      forall b evs,
        length (snd (run_t b evs)) = length evs.
    Proof.
      intros b evs; revert b.
      induction evs as [|e rest IH]; intros b; simpl; [reflexivity|].
      specialize (IH (fst (step_tbout b e))). simpl in IH. now rewrite IH.
    Qed.

    Lemma stale_attack_drops_priority :
      forall now f,
        st (base f) = Attack ->
        fresh_since now (last_threat f) threat_fresh_ticks = false ->
        priority_at now f = 0.
    Proof.
      intros now f Hst Hfresh. unfold priority_at. rewrite Hst. simpl.
      rewrite Hfresh. reflexivity.
    Qed.

    Lemma stale_riposte_drops_priority :
      forall now f,
        st (base f) = Riposte ->
        fresh_since now (last_threat f) riposte_fresh_ticks = false ->
        priority_at now f = 0.
    Proof.
      intros now f Hst Hfresh. unfold priority_at. rewrite Hst. simpl.
      rewrite Hfresh. reflexivity.
    Qed.

    Lemma riposte_fresh_priority :
      forall now f,
        st (base f) = Riposte ->
        fresh_since now (last_threat f) riposte_fresh_ticks = true ->
        priority_at now f = 2.
    Proof.
      intros now f Hst Hfresh. unfold priority_at. rewrite Hst. simpl.
      rewrite Hfresh. reflexivity.
    Qed.

    Lemma attack_fresh_priority :
      forall now f,
        st (base f) = Attack ->
        fresh_since now (last_threat f) threat_fresh_ticks = true ->
        priority_at now f = 1.
    Proof.
      intros now f Hst Hfresh. unfold priority_at. rewrite Hst. simpl.
      rewrite Hfresh. reflexivity.
    Qed.

    (** Threat-producing actions (start or renew attack lines). *)
    Definition sets_threat (a:Action) : bool :=
      match a with
      | StartAttack | LaunchRemise | LaunchRiposte => true
      | _ => false
      end.

    Lemma advance_t_no_threat_keeps_none :
      forall now a f,
        sets_threat a = false ->
        last_threat f = None ->
        last_threat (advance_t now a f) = None.
    Proof.
      intros now a f Hset Hlt. destruct a; simpl in *; try discriminate; auto.
    Qed.

    Definition no_left_threat (evs:list TExchangeEvent) : Prop :=
      forall e, In e evs -> sets_threat (eL e) = false.

    Lemma run_t_preserves_left_last_threat_none :
      forall b evs,
        last_threat (tleft b) = None ->
        no_left_threat evs ->
        last_threat (tleft (fst (run_t b evs))) = None.
    Proof.
      intros b evs; revert b.
      induction evs as [|e rest IH]; intros b Hlt Hno; simpl; auto.
      pose proof (Hno e (or_introl eq_refl)) as Hhead.
      assert (Htail : no_left_threat rest) by (intros e' Hin; apply Hno; simpl; auto).
      set (bc := step_tbout b e).
      assert (Hlt' : last_threat (tleft (fst bc)) = None).
      { unfold bc, step_tbout. destruct b as [bl br]; simpl in *.
        eapply advance_t_no_threat_keeps_none; eauto. }
      apply IH; auto.
    Qed.

    Definition tneutral_fencer : TFencer :=
      {| base := neutral_fencer; last_threat := None; last_parry := None |}.

    Lemma advance_t_riposte_requires_parry :
      forall now f,
        st (base (advance_t now LaunchRiposte f)) = Riposte ->
        has_parried (base f) = true.
    Proof.
      intros now f Hst. unfold advance_t in Hst.
      destruct (has_parried (base f)) eqn:Hparry; simpl in Hst.
      - reflexivity.
      - rewrite Hparry in Hst. simpl in Hst. discriminate Hst.
    Qed.

    (** Fresh riposte defeats stale attack on double-light. *)
    Lemma fresh_riposte_beats_stale_attack :
      forall now tA tR,
        fresh_since now (Some tR) riposte_fresh_ticks = true ->
        fresh_since now (Some tA) threat_fresh_ticks = false ->
        arbiter_t now
          {| base := {| st := Riposte; line_displaced := false; has_parried := true |};
             last_threat := Some tR; last_parry := Some tR |}
          {| base := {| st := Attack; line_displaced := false; has_parried := false |};
             last_threat := Some tA; last_parry := None |}
          LBoth = PointLeft.
    Proof.
      intros now tA tR HfreshR HstaleA.
      set (l :=
        {| base := {| st := Riposte; line_displaced := false; has_parried := true |};
           last_threat := Some tR; last_parry := Some tR |}).
      set (r :=
        {| base := {| st := Attack; line_displaced := false; has_parried := false |};
           last_threat := Some tA; last_parry := None |}).
      assert (Pl : priority_at now l = 2).
      { apply riposte_fresh_priority; simpl; auto. }
      assert (Pr : priority_at now r = 0).
      { apply stale_attack_drops_priority; simpl; auto. }
      unfold arbiter_t. rewrite Pl, Pr. simpl. reflexivity.
    Qed.

    (** Double stale attacks yield no single priority. *)
    Lemma stale_attacks_simultaneous :
      forall now tL tR,
        fresh_since now (Some tL) threat_fresh_ticks = false ->
        fresh_since now (Some tR) threat_fresh_ticks = false ->
        arbiter_t now
          {| base := {| st := Attack; line_displaced := false; has_parried := false |};
             last_threat := Some tL; last_parry := None |}
          {| base := {| st := Attack; line_displaced := false; has_parried := false |};
             last_threat := Some tR; last_parry := None |}
          LBoth = Simultaneous.
    Proof.
      intros now tL tR HstaleL HstaleR.
      set (l :=
        {| base := {| st := Attack; line_displaced := false; has_parried := false |};
           last_threat := Some tL; last_parry := None |}).
      set (r :=
        {| base := {| st := Attack; line_displaced := false; has_parried := false |};
           last_threat := Some tR; last_parry := None |}).
      assert (Pl : priority_at now l = 0) by (apply stale_attack_drops_priority; simpl; auto).
      assert (Pr : priority_at now r = 0) by (apply stale_attack_drops_priority; simpl; auto).
      unfold arbiter_t. rewrite Pl, Pr. simpl. reflexivity.
    Qed.

    (**************************************************************)
    (** Recovery/afterblow-aware gated threats with cooldown.    *)
    (**************************************************************)

    Parameter recovery_ticks : nat.
    Parameter afterblow_ticks : nat.
    Parameter min_beat_ticks : nat.          (* min time between distinct threats *)
    Parameter min_parry_to_riposte : nat.    (* min time from parry to valid riposte *)

    Record RFencer := {
      rf : TFencer;
      cooldown : nat;
      afterblow : option nat;
      last_beat : option nat
    }.

    Record RBout := { rleft : RFencer; rright : RFencer; last_tick : nat }.

    Definition decay (c elapsed:nat) : nat := c - elapsed.

    Definition advance_t_cooldown (elapsed now:nat) (a:Action) (f:RFencer) : RFencer :=
      let decayed := decay (cooldown f) elapsed in
      let tf_raw :=
        match a with
        | LaunchRiposte =>
            match last_parry (rf f) with
            | Some tp =>
                if (now - tp) <? min_parry_to_riposte
                then advance_t now NoOp (rf f)  (* too fast; ignore *)
                else advance_t now a (rf f)
            | None => advance_t now NoOp (rf f)
            end
        | _ => advance_t now a (rf f)
        end in
      let gated_last :=
        if sets_threat a then
          if decayed =? 0 then last_threat tf_raw else None
        else last_threat tf_raw in
      let gated_last :=
        match a, last_beat f with
        | StartAttack, Some tb =>
            if (now - tb) <? min_beat_ticks then None else gated_last
        | LaunchRemise, Some tb =>
            if (now - tb) <? min_beat_ticks then None else gated_last
        | _, _ => gated_last
        end in
      let tf_final :=
        {| base := base tf_raw;
           last_threat := gated_last;
           last_parry := last_parry tf_raw |} in
      let cooldown' :=
        if sets_threat a then
          if decayed =? 0 then recovery_ticks else decayed
        else decayed in
      let afterblow' :=
        match sets_threat a, afterblow f with
        | true, _ => Some now  (* mark this side as having just landed/triggered *)
        | false, Some t0 =>
            if (now - t0) <=? afterblow_ticks then Some t0 else None
        | _, None => None
        end in
      let last_beat' :=
        match a with
        | StartAttack | LaunchRemise | LaunchRiposte => Some now
        | _ => last_beat f
        end in
      {| rf := tf_final; cooldown := cooldown'; afterblow := afterblow'; last_beat := last_beat' |}.

    Definition afterblow_active (now:nat) (f:RFencer) : bool :=
      match afterblow f with
      | None => false
      | Some t0 => (now - t0) <=? afterblow_ticks
      end.

    Definition arbiter_r (now:nat) (l r:RFencer) (lg:Light) : Call :=
      let base_call := arbiter_t now (rf l) (rf r) lg in
      match base_call with
      | PointLeft =>
          if afterblow_active now r then NoPoint else PointLeft
      | PointRight =>
          if afterblow_active now l then NoPoint else PointRight
      | _ => base_call
      end.

    Definition step_r_bout (b:RBout) (e:TExchangeEvent) : RBout * Call :=
      let elapsed := (tick e) - (last_tick b) in
      let l' := advance_t_cooldown elapsed (tick e) (eL e) (rleft b) in
      let r' := advance_t_cooldown elapsed (tick e) (eR e) (rright b) in
      let lg := lights_of_contacts (eContact e) in
      ({| rleft := l'; rright := r'; last_tick := tick e |}, arbiter_r (tick e) l' r' lg).

    Fixpoint run_r (b:RBout) (evs:list TExchangeEvent) : RBout * list Call :=
      match evs with
      | nil => (b, nil)
      | e :: rest =>
          let bc := step_r_bout b e in
          let rc := run_r (fst bc) rest in
          (fst rc, (snd bc) :: (snd rc))
      end.

    Lemma run_r_call_length :
      forall b evs,
        length (snd (run_r b evs)) = length evs.
    Proof.
      intros b evs; revert b.
      induction evs as [|e rest IH]; intros b; simpl; [reflexivity|].
      specialize (IH (fst (step_r_bout b e))). simpl in IH. now rewrite IH.
    Qed.

    Lemma cooldown_nonnegative :
      forall c elapsed, decay c elapsed <= c.
    Proof.
      intros c elapsed. unfold decay. lia.
    Qed.

    Lemma gated_threat_requires_ready :
      forall elapsed now a f,
        sets_threat a = true ->
        decay (cooldown f) elapsed <> 0 ->
        last_threat (rf (advance_t_cooldown elapsed now a f)) = None.
    Proof.
      intros elapsed now a f Hset Hnz.
      unfold advance_t_cooldown. rewrite Hset.
      apply Nat.eqb_neq in Hnz. rewrite Hnz.
      destruct a; simpl; try reflexivity;
        try (destruct (last_beat f); simpl;
             try reflexivity;
             destruct (now - n <? min_beat_ticks); reflexivity);
        try (destruct (last_parry (rf f)); simpl;
             try reflexivity;
             destruct (now - n <? min_parry_to_riposte); simpl; reflexivity).
    Qed.

    Definition rneutral_fencer : RFencer :=
      {| rf := tneutral_fencer; cooldown := 0; afterblow := None; last_beat := None |}.

    Lemma blocked_attack_by_cooldown :
      forall k,
        snd (step_r_bout {| rleft := {| rf := tneutral_fencer; cooldown := S k; afterblow := None; last_beat := None |};
                            rright := rneutral_fencer; last_tick := 0 |}
                           {| tick := 0; eL := StartAttack; eR := NoOp;
                              eContact := {| cL := Some 0; cR := None |} |})
        = NoPoint.
    Proof. intros; reflexivity. Qed.

    Lemma ready_attack_scores_left :
      snd (step_r_bout {| rleft := rneutral_fencer; rright := rneutral_fencer; last_tick := 0 |}
                       {| tick := 0; eL := StartAttack; eR := NoOp;
                          eContact := {| cL := Some 0; cR := None |} |})
      = PointLeft.
    Proof. reflexivity. Qed.

    (** Afterblow suppression: if opponent is within afterblow window, a would-be score is nulled. *)
    Lemma afterblow_cancels_right_call :
      forall now l r lg,
        afterblow_active now l = true ->
        arbiter_t now (rf l) (rf r) lg = PointRight ->
        arbiter_r now l r lg = NoPoint.
    Proof.
      intros now l r lg Hactive Hcall.
      unfold arbiter_r. rewrite Hcall, Hactive. reflexivity.
    Qed.

    Lemma afterblow_window_expires_restores_score :
      forall now l r lg,
        afterblow_active now l = false ->
        arbiter_t now (rf l) (rf r) lg = PointRight ->
        arbiter_r now l r lg = PointRight.
    Proof.
      intros now l r lg Hact Hcall.
      unfold arbiter_r. rewrite Hcall, Hact. reflexivity.
    Qed.

    (** Scenario: left scored at tick 0; right hits within afterblow window at dt -> no point for right. *)
    Lemma afterblow_suppresses_late_right :
      forall dt,
        dt <= afterblow_ticks ->
        snd (step_r_bout
               {| rleft := {| rf := tneutral_fencer; cooldown := 0; afterblow := Some 0; last_beat := None |};
                  rright := rneutral_fencer; last_tick := 0 |}
               {| tick := dt; eL := NoOp; eR := StartAttack;
                  eContact := {| cL := None; cR := Some dt |} |})
        = NoPoint.
      Proof.
        intros dt Hle.
        unfold step_r_bout, lights_of_contacts, arbiter_r, afterblow_active.
        simpl.
        assert (Hd : (dt - 0) <=? afterblow_ticks = true) by (apply Nat.leb_le; lia).
        rewrite Hd. simpl.
        set (lstate := {| base := neutral_fencer; last_threat := None; last_parry := None |}).
        set (rstate := {| base := {| st := Attack; line_displaced := false; has_parried := false |};
                          last_threat := Some dt; last_parry := None |}).
        assert (Pl : priority_at dt lstate = 0) by reflexivity.
        assert (Hfresh : fresh_since dt (Some dt) threat_fresh_ticks = true).
        { unfold fresh_since. rewrite Nat.leb_refl, Nat.sub_diag. apply Nat.leb_le. lia. }
        assert (Pr : priority_at dt rstate = 1).
        { apply attack_fresh_priority; simpl; auto. }
        rewrite Pl, Pr. simpl. rewrite Hd. reflexivity.
      Qed.

  End Timed.

End FencingPriority.
