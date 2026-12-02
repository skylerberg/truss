%token UPPER LOWER UNDERSCORE INTEGER FLOAT STRING TAGGED NEWLINE EOF

%token ASSERT BREAK CAPABILITY CONCURRENT CONTINUE COST DECREASES DERIVES ECHO ELSE
%token ENSURES EXISTS FALSE FN FOR FORALL IF IMPL IN INDIRECT INTERNAL INVARIANT IS LAW LENDS
%token LET MATCH MODIFIES MUT OPAQUE OWN PARALLEL PROOF PROVIDE PUBLIC REQUIRES RETURN
%token SELF SELF_TYPE TEST THEOREM TODO TRAIT TRUE TYPE UNLESS UNREACHABLE USE USES
%token VAR VIEW WHEN WHILE WITH

%token LPAREN RPAREN LBRACKET RBRACKET LBRACE RBRACE COMMA COLON
%token DOT DOTDOT DOTDOTEQ ARROW FATARROW QUESTION BAR
%token EQ PLUSEQ MINUSEQ STAREQ SLASHEQ PERCENTEQ AMPEQ BAREQ CARETEQ SHLEQ SHREQ
%token PLUS MINUS STAR SLASH PERCENT EQEQ NEQ LT LE GT GE ANDAND OROR IMPLIES
%token BANG AMP CARET TILDE SHL SHR

%nonassoc if_without_else
%nonassoc ELSE
%nonassoc return_without_value
%nonassoc LBRACE LOWER

%start <unit> file

%start <unit> snippet_use snippet_definition snippet_signature snippet_statement

%%

comma_list(X):
  | { () }
  | X { () }
  | X COMMA comma_list(X) { () }

comma_list1(X):
  | X { () }
  | X COMMA comma_list(X) { () }

newline_opt:
  | { () }
  | NEWLINE { () }

newline_separated(X):
  | { () }
  | newline_separated1(X) { () }

newline_separated1(X):
  | X { () }
  | X NEWLINE newline_separated1(X) { () }

file:
  | list(top_item) EOF { () }

snippet_use:
  | use_declaration EOF { () }

snippet_definition:
  | definition EOF { () }

snippet_signature:
  | visibility_opt FN function_name generics_opt parameters result_opt list(clause) EOF { () }

snippet_statement:
  | statement EOF { () }

top_item:
  | use_declaration NEWLINE { () }
  | definition NEWLINE { () }

use_declaration:
  | USE module_path { () }

module_path:
  | LOWER { () }
  | module_path DOT LOWER { () }

qualified_upper:
  | UPPER { () }
  | module_path DOT UPPER { () }

definition:
  | visibility_opt function_definition { () }
  | visibility_opt type_definition { () }
  | visibility_opt trait_definition { () }
  | impl_definition { () }
  | visibility_opt capability_definition { () }
  | visibility_opt constant { () }
  | test_definition { () }
  | visibility_opt theorem_definition { () }
  | law_proof { () }

visibility_opt:
  | { () }
  | PUBLIC { () }
  | PUBLIC OPAQUE { () }
  | INTERNAL { () }
  | INTERNAL OPAQUE { () }

function_definition:
  | FN function_name generics_opt parameters result_opt list(clause)
    newline_opt block { () }

function_name:
  | LOWER { () }
  | type_head DOT LOWER { () }

type_head:
  | qualified_upper generics_opt { () }

parameters:
  | LPAREN comma_list(parameter) RPAREN { () }

parameter:
  | mode_opt SELF { () }
  | LOWER COLON mode_opt type_expression default_opt { () }

default_opt:
  | { () }
  | EQ expression { () }

mode_opt:
  | { () }
  | MUT { () }
  | OWN { () }

result_opt:
  | { () }
  | ARROW type_expression { () }
  | LENDS mode_opt type_expression { () }

signature:
  | FN LOWER generics_opt parameters result_opt list(clause) { () }

clause:
  | USES separated_nonempty_list(COMMA, capability_use) { () }
  | REQUIRES expression when_opt { () }
  | ENSURES expression when_opt { () }
  | DECREASES separated_nonempty_list(COMMA, expression) when_opt { () }
  | MODIFIES separated_nonempty_list(COMMA, expression) { () }
  | COST cost when_opt { () }

capability_use:
  | capability_reference { () }
  | capability_reference UNLESS separated_nonempty_list(ANDAND, unless_atom) { () }

unless_atom:
  | UPPER COLON bound_list { () }
  | SELF_TYPE COLON bound_list { () }
  | comparison { () }

when_opt:
  | { () }
  | WHEN condition { () }

condition:
  | separated_nonempty_list(ANDAND, bound_condition) { () }

bound_condition:
  | type_expression COLON bound_list { () }

capability_list:
  | separated_nonempty_list(COMMA, capability_reference) { () }

capability_reference:
  | path_type { () }
  | SELF_TYPE DOT UPPER { () }
  | UPPER DOT UPPER { () }
  | LOWER UPPER { () }

cost:
  | LOWER cost_after_word { () }

cost_after_word:
  | marked_bound { () }
  | LPAREN call_target RPAREN bound { () }
  | LOWER cost_after_second_word { () }

cost_after_second_word:
  | { () }
  | marked_bound { () }
  | LOWER { () }
  | LPAREN call_target RPAREN bound { () }

call_target:
  | LOWER { () }
  | path_type { () }
  | path_type DOT LOWER { () }

bound:
  | marked_bound { () }
  | LOWER { () }

marked_bound:
  | UPPER LPAREN expression RPAREN { () }
  | LE expression { () }
  | EQEQ expression { () }

type_definition:
  | TYPE UPPER generics_opt type_body list(type_clause) { () }
  | LOWER TYPE UPPER generics_opt type_body list(type_clause) { () }

type_body:
  | fields { () }
  | EQ variants { () }
  | EQ TODO { () }

fields:
  | LPAREN comma_list(field) RPAREN { () }

field:
  | LOWER COLON type_expression default_opt { () }

variants:
  | separated_nonempty_list(BAR, variant) { () }
  | BAR separated_nonempty_list(BAR, variant) { () }

variant:
  | UPPER { () }
  | UPPER fields { () }
  | INDIRECT UPPER { () }
  | INDIRECT UPPER fields { () }

type_clause:
  | INVARIANT expression { () }
  | DERIVES separated_nonempty_list(COMMA, path_type) { () }
  | COST LOWER expression { () }

type_expression:
  | path_type { () }
  | SELF_TYPE { () }
  | SELF_TYPE DOT UPPER { () }
  | UPPER DOT UPPER { () }
  | function_type { () }
  | LPAREN function_type nonempty_list(function_type_clause) RPAREN { () }
  | VIEW type_expression { () }

path_type:
  | qualified_upper { () }
  | qualified_upper type_arguments { () }

type_arguments:
  | LBRACKET comma_list1(type_argument) RBRACKET { () }

type_argument:
  | type_expression { () }
  | INTEGER { () }
  | LOWER { () }
  | UPPER EQ type_expression { () }

function_type:
  | FN LPAREN comma_list(function_type_parameter) RPAREN { () }
  | FN LPAREN comma_list(function_type_parameter) RPAREN ARROW type_expression { () }

function_type_parameter:
  | type_expression { () }
  | MUT type_expression { () }
  | OWN type_expression { () }
  | LOWER COLON mode_opt type_expression { () }

function_type_clause:
  | USES capability_list { () }
  | COST cost { () }
  | MODIFIES separated_nonempty_list(COMMA, expression) { () }
  | REQUIRES expression { () }
  | ENSURES expression { () }

generics_opt:
  | { () }
  | LBRACKET comma_list1(generic_parameter) RBRACKET { () }

generic_parameter:
  | UPPER { () }
  | UPPER COLON bound_list { () }
  | LOWER COLON type_expression { () }

bound_list:
  | separated_nonempty_list(PLUS, path_type) { () }

trait_definition:
  | TRAIT UPPER generics_opt supertraits_opt newline_opt LBRACE trait_members RBRACE { () }

supertraits_opt:
  | { () }
  | COLON bound_list { () }

trait_members:
  | { () }
  | trait_members1 { () }

trait_members1:
  | trait_member { () }
  | trait_member NEWLINE trait_members1 { () }
  | signature { () }
  | signature NEWLINE trait_members1 { () }
  | signature NEWLINE block { () }
  | signature NEWLINE block NEWLINE trait_members1 { () }

trait_member:
  | signature block { () }
  | TYPE UPPER { () }
  | TYPE UPPER COLON bound_list { () }
  | CAPABILITY UPPER { () }
  | LAW LOWER parameters list(law_requires) newline_opt block { () }

law_requires:
  | REQUIRES expression { () }

impl_definition:
  | IMPL path_type FOR type_head option(impl_uses) newline_opt
    LBRACE newline_separated(impl_item) RBRACE { () }

impl_uses:
  | USES capability_list { () }

impl_item:
  | signature newline_opt block { () }
  | TYPE UPPER EQ type_expression { () }
  | CAPABILITY UPPER EQ separated_nonempty_list(COMMA, capability_use) { () }

capability_definition:
  | CAPABILITY UPPER newline_opt LBRACE newline_separated(signature) RBRACE { () }

constant:
  | LET constant_name COLON type_expression EQ expression { () }

constant_name:
  | LOWER { () }
  | type_head DOT LOWER { () }

test_definition:
  | TEST STRING newline_opt block { () }
  | TEST STRING USES capability_list newline_opt block { () }

theorem_definition:
  | THEOREM LOWER generics_opt parameters list(clause) newline_opt block { () }

law_proof:
  | PROOF path_type DOT LOWER FOR type_head newline_opt block { () }

block:
  | LBRACE newline_separated(statement) RBRACE { () }

statement:
  | LET binding_pattern EQ expression else_opt { () }
  | VAR binding_pattern EQ expression else_opt { () }
  | expression { () }
  | expression assignment_operator expression { () }
  | FOR binding_pattern IN expression list(loop_clause) newline_opt block { () }
  | WHILE expression list(loop_clause) newline_opt block { () }
  | PARALLEL block { () }
  | PARALLEL FOR binding_pattern IN expression list(loop_clause) newline_opt block { () }
  | CONCURRENT block { () }
  | CONCURRENT FOR binding_pattern IN expression list(loop_clause) newline_opt block { () }
  | PROOF block { () }
  | ASSERT expression { () }
  | ASSERT expression LOWER LOWER { () }

binding_pattern:
  | pattern annotation_opt { () }
  | pattern COMMA separated_nonempty_list(COMMA, pattern) { () }

annotation_opt:
  | { () }
  | COLON type_expression { () }

else_opt:
  | { () }
  | ELSE block { () }

assignment_operator:
  | EQ { () } | PLUSEQ { () } | MINUSEQ { () } | STAREQ { () } | SLASHEQ { () }
  | PERCENTEQ { () } | AMPEQ { () } | BAREQ { () } | CARETEQ { () }
  | SHLEQ { () } | SHREQ { () }

loop_clause:
  | INVARIANT expression when_opt { () }
  | DECREASES separated_nonempty_list(COMMA, expression) when_opt { () }
  | COST cost when_opt { () }

expression:
  | ECHO expression { () }
  | RETURN %prec return_without_value { () }
  | RETURN expression { () }
  | implication { () }
  | bitwise { () }

implication:
  | implication_operand { () }
  | logical IMPLIES implication_operand { () }

implication_operand:
  | logical { () }
  | quantified { () }

quantified:
  | quantifier { () }
  | comparison ANDAND quantifier { () }
  | and_chain ANDAND quantifier { () }
  | comparison OROR quantifier { () }
  | or_chain OROR quantifier { () }

quantifier:
  | FORALL binder FATARROW expression { () }
  | EXISTS binder FATARROW expression { () }

binder:
  | pattern IN expression { () }
  | LOWER COLON type_expression { () }

logical:
  | comparison { () }
  | and_chain { () }
  | or_chain { () }

and_chain:
  | comparison ANDAND comparison { () }
  | and_chain ANDAND comparison { () }

or_chain:
  | comparison OROR comparison { () }
  | or_chain OROR comparison { () }

comparison:
  | range { () }
  | range comparison_operator range { () }
  | range_other IS pattern { () }

comparison_operator:
  | EQEQ { () } | NEQ { () } | LT { () } | LE { () } | GT { () } | GE { () }

range:
  | not_expression { () }
  | range_other { () }

range_other:
  | additive_other { () }
  | additive DOTDOT additive { () }
  | additive DOTDOTEQ additive { () }

additive:
  | not_expression { () }
  | additive_other { () }

additive_other:
  | multiplicative_other { () }
  | additive PLUS multiplicative { () }
  | additive MINUS multiplicative { () }

multiplicative:
  | not_expression { () }
  | multiplicative_other { () }

multiplicative_other:
  | prefix_other { () }
  | multiplicative STAR prefix { () }
  | multiplicative SLASH prefix { () }
  | multiplicative PERCENT prefix { () }

bitwise:
  | and_bits { () }
  | or_bits { () }
  | xor_bits { () }
  | shift_bits { () }

and_bits:
  | prefix AMP prefix { () }
  | and_bits AMP prefix { () }

or_bits:
  | prefix BAR prefix { () }
  | or_bits BAR prefix { () }

xor_bits:
  | prefix CARET prefix { () }
  | xor_bits CARET prefix { () }

shift_bits:
  | prefix SHL prefix { () }
  | prefix SHR prefix { () }
  | shift_bits SHL prefix { () }
  | shift_bits SHR prefix { () }

prefix:
  | not_expression { () }
  | prefix_other { () }

not_expression:
  | BANG prefix { () }

prefix_other:
  | MINUS prefix { () }
  | TILDE prefix { () }
  | MUT postfix { () }
  | OWN postfix { () }
  | postfix { () }

postfix:
  | primary { () }
  | postfix DOT LOWER { () }
  | postfix DOT UPPER { () }
  | postfix DOT ENSURES { () }
  | postfix DOT TAGGED { () }
  | postfix LBRACKET brackets RBRACKET { () }
  | postfix LPAREN comma_list(argument) RPAREN { () }
  | postfix QUESTION { () }
  | postfix WITH LPAREN comma_list(update) RPAREN { () }

brackets:
  | comma_list1(bracket_item) { () }
  | DOTDOT { () }
  | DOTDOT additive { () }
  | DOTDOTEQ additive { () }
  | additive DOTDOT { () }

bracket_item:
  | expression { () }
  | UPPER EQ type_expression { () }
  | VIEW type_expression { () }

argument:
  | expression { () }
  | LOWER COLON expression { () }

update:
  | expression { () }
  | expression COLON expression { () }

primary:
  | INTEGER { () } | FLOAT { () } | STRING { () } | TAGGED { () }
  | TRUE { () } | FALSE { () } | TODO { () } | UNREACHABLE { () }
  | BREAK { () } | CONTINUE { () } | SELF { () } | SELF_TYPE { () }
  | LOWER { () }
  | UPPER { () }
  | LPAREN expression RPAREN { () }
  | LBRACKET comma_list(expression) RBRACKET { () }
  | LBRACKET COLON RBRACKET { () }
  | LBRACKET map_entries RBRACKET { () }
  | lambda { () }
  | if_expression { () }
  | match_expression { () }
  | provide_expression { () }
  | block { () }

map_entries:
  | map_entry { () }
  | map_entry COMMA { () }
  | map_entry COMMA map_entries { () }

map_entry:
  | expression COLON expression { () }

lambda:
  | FN LPAREN comma_list(lambda_parameter) RPAREN newline_opt block { () }
  | FN LPAREN comma_list(lambda_parameter) RPAREN MODIFIES separated_nonempty_list(COMMA, lambda_modified)
    newline_opt block { () }

lambda_modified:
  | LOWER { () }
  | SELF { () }

lambda_parameter:
  | pattern { () }
  | pattern COLON mode_opt type_expression { () }

if_expression:
  | IF expression newline_opt block %prec if_without_else { () }
  | IF expression newline_opt block ELSE block { () }
  | IF expression newline_opt block ELSE if_expression { () }

match_expression:
  | MATCH separated_nonempty_list(COMMA, expression) newline_opt
    LBRACE newline_separated(arm) RBRACE { () }

arm:
  | separated_nonempty_list(COMMA, pattern) guard_opt FATARROW statement { () }

guard_opt:
  | { () }
  | IF expression { () }

provide_expression:
  | PROVIDE separated_nonempty_list(COMMA, expression) newline_opt block { () }

tagged_string:
  | TAGGED { () }
  | module_path DOT TAGGED { () }

pattern:
  | separated_nonempty_list(BAR, pattern_primary) { () }

pattern_primary:
  | UNDERSCORE { () }
  | LOWER { () }
  | range_end { () }
  | range_end DOTDOT range_end { () }
  | range_end DOTDOTEQ range_end { () }
  | UPPER { () }
  | UPPER pattern_fields { () }
  | pattern_fields { () }

range_end:
  | literal_pattern { () }
  | constant_reference { () }

constant_reference:
  | module_path DOT LOWER { () }
  | qualified_upper DOT LOWER { () }

literal_pattern:
  | INTEGER { () }
  | MINUS INTEGER { () }
  | TRUE { () }
  | FALSE { () }
  | STRING { () }
  | tagged_string { () }

pattern_fields:
  | LPAREN comma_list(pattern_field) RPAREN { () }

pattern_field:
  | LOWER COLON pattern { () }
  | pattern { () }
  | DOTDOT { () }
