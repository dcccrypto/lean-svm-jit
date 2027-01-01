import sys
M={
 'frames':('memory.rs','((calls + 1) * STACK_FRAME_SIZE).max(self.stack_open as usize)','(self.stack_open as usize).max(STACK_FRAME_SIZE * (calls > 999) as usize)'),
 'one-frame-less':('memory.rs','((calls + 1) * STACK_FRAME_SIZE)','(calls * STACK_FRAME_SIZE)'),
 'not-noted':('memory.rs','            self.stack_open = end.next_multiple_of(STACK_STEP).min(self.stack.len);\n','            return Some(self.stack.host_ptr + off);\n'),
 'start-noted':('memory.rs','self.stack_open = end.next','self.stack_open = off.next'),
 'stack-longer':('memory.rs','.filter(|end| *end <= self.stack.len)','.filter(|end| *end <= self.stack.len + 1)'),
 'after-call':('syscalls.rs','                    ctx.previous_input = Default::default();\n',''),
 'read-only':('opt_jit.rs','''            e.jcc(Cond::E, trap_lbl);
        }
        e.emit_all(&[
            X64Insn::Load64(Reg::Rcx, Reg::R15, r_off + 16),''','''            if r_off != CTX_PREVIOUS_INPUT_OFF { e.jcc(Cond::E, trap_lbl); }
        }
        e.emit_all(&[
            X64Insn::Load64(Reg::Rcx, Reg::R15, r_off + 16),'''),
 'no-add-back':('opt_jit.rs','    e.emit(X64Insn::AddRegMem64(Reg::Rax, Reg::R15, CTX_PREVIOUS_INPUT_OFF));\n',''),
 'sha':('crypto.rs','_mm_alignr_epi8(w3, w2, 4)','_mm_alignr_epi8(w3, w2, 8)'),
}
f,a,b=M[sys.argv[1]]; p='src/'+f; s=open(p).read(); assert s.count(a)==1,(a,s.count(a)); open(p,'w').write(s.replace(a,b))
