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

(* Wasm_ast when the WebAssembly backend, the library coq-qcert-wasm, is
 * not installed (see compiler/dune).  The extracted compiler still names
 * these, for the WebAssembly targets (Extract Constant in WasmAst.v,
 * ImpEJsontoWasmAst.v and WasmAsttoWasmBinary.v); each fails if it is
 * called. *)

type t

let unavailable f =
  failwith ("Wasm_ast." ^ f ^ ": the WebAssembly backend is not installed"
            ^ " (it is the opam package coq-qcert-wasm)")

let imp_ejson_to_wasm_ast _fopmap _hierarchy _imp = unavailable "imp_ejson_to_wasm_ast"
let eval _module _env = unavailable "eval"
let to_string _module = unavailable "to_string"
let to_binary _module = unavailable "to_binary"
