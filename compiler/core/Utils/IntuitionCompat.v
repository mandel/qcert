(*
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *)

(** Rocq 9.2 removed a fallback of [intuition] (rocq#21129): when
[auto] did not solve a goal it left, Rocq 9.0 tried [auto with *],
and many proofs of Q*cert rely on it. This restores Rocq 9.0's
default solver for [intuition], without its deprecation warning.

Since Rocq 9.1, an Ltac redefinition persists through [Require], so
it applies to every file that requires this one, directly or not:
here, everything that requires [CoqLibAdd], and [Digits]. *)

Ltac Tauto.intuition_solver ::=
  first [ solve [auto] | solve [auto with *] | idtac ].
