import sys, json, base64, http.server
mode = sys.argv[1]
raw = bytearray(open(sys.argv[2], "rb").read())
class H(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        self.rfile.read(int(self.headers.get("Content-Length", 0)))
        if mode == "half":
            body = b'{"jsonrpc":"2.0","result":{"value":{"owner":"BPFLoader2111111111111111111111111111111111","data":["' + base64.b64encode(bytes(raw[:50000])) + b'","base64"]}}}'
        elif mode == "flip":
            b = bytearray(raw); b[40000] ^= 1
            body = b'{"jsonrpc":"2.0","result":{"value":{"owner":"BPFLoader2111111111111111111111111111111111","data":["' + base64.b64encode(bytes(b)) + b'","base64"]}}}'
        elif mode == "junk":
            body = b'<html>busy</html>'
        else:
            body = b'{"jsonrpc":"2.0","error":{"code":429,"message":"Too many requests"}}'
        self.send_response(200); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
    def log_message(self, *a): pass
http.server.HTTPServer(("127.0.0.1", int(sys.argv[3])), H).serve_forever()
